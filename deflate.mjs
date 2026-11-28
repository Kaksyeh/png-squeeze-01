// deflate.mjs — an optimal-parsing DEFLATE compressor, written from scratch.
// It tokenizes the input with a hash-chain longest-match search, then picks the
// cheapest token stream by shortest-path dynamic programming over the literal /
// match choices (match costs from the Huffman code lengths, so the parse and the
// codes agree), iterates the parse/code-length fit three times in the manner of
// zopfli, and emits dynamic-Huffman blocks (or fixed-Huffman when that is
// smaller). Deterministic: no clock, no randomness, fixed block sizes.
// API: deflateOptimal(raw: Uint8Array) -> Uint8Array (a zlib stream).

// ---- DEFLATE tables (RFC 1951) ----
// Length symbol: [base length, extra bits] for symbols 257..285.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance symbol: [base distance, extra bits] for symbols 0..29.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// length symbol and extra bits for a match length 3..258 (symbols 257..285:
// Uint16Array, because the values do not fit in a byte).
const LEN_SYM = new Uint16Array(259);
const LEN_SYM_EXTRA = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const hi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let l = LEN_BASE[s]; l <= hi; l++) { LEN_SYM[l] = 257 + s; LEN_SYM_EXTRA[l] = LEN_EXTRA[s]; }
}
// distance symbol and extra bits for a distance 1..32768.
const DIST_SYM = new Uint8Array(32769);
const DIST_SYM_EXTRA = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const hi = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = DIST_BASE[s]; d <= hi; d++) { DIST_SYM[d] = s; DIST_SYM_EXTRA[d] = DIST_EXTRA[s]; }
}
// Fixed-Huffman code lengths.
const FIXED_LITLEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LITLEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LITLEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LITLEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LITLEN[i] = 8;
const FIXED_DIST = new Uint8Array(32).fill(5);
// Code-length-code order (RFC 1951).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;
const BLOCK = 262144;

// ---- Bit writer ----
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(1024, capacity));
    this.pos = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  grow(need) {
    if (this.pos + need + 8 > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.pos + need + 1024));
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  writeByte(b) {
    this.grow(1);
    this.buf[this.pos++] = b & 0xff;
  }
  writeBits(value, count) {
    this.acc |= (value << this.nbits) >>> 0;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.grow(1);
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      this.grow(1);
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0;
      this.nbits = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

// ---- Length-limited Huffman code lengths (package-merge) ----
// Returns Uint8Array of code lengths (0 = unused), each <= maxLen, minimizing
// sum(freq * len) under the Kraft sum. Verified against a heap Huffman on random
// frequency tables in testing (same cost when the limit does not bind).
function packageMergeLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const used = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) used.push(i);
  if (used.length === 0) return lengths;
  if (used.length === 1) { lengths[used[0]] = 1; return lengths; }
  // Items carry a multiset of symbols with packaging counts.
  const sorted = used.map((i) => ({ w: freqs[i], m: new Map([[i, 1]]) }))
    .sort((a, b) => a.w - b.w);
  let prev = sorted;
  for (let level = 1; level < maxLen; level++) {
    const packaged = [];
    for (let j = 0; j + 1 < prev.length; j += 2) {
      const a = prev[j], b = prev[j + 1];
      const m = new Map(a.m);
      for (const [s, c] of b.m) m.set(s, (m.get(s) || 0) + c);
      packaged.push({ w: a.w + b.w, m });
    }
    if (prev.length % 2 === 1) packaged.push(prev[prev.length - 1]);
    // Merge the two weight-sorted lists.
    const merged = [];
    let a = 0, b = 0;
    while (a < packaged.length && b < sorted.length) {
      if (packaged[a].w <= sorted[b].w) merged.push(packaged[a++]);
      else merged.push(sorted[b++]);
    }
    while (a < packaged.length) merged.push(packaged[a++]);
    while (b < sorted.length) merged.push(sorted[b++]);
    prev = merged;
  }
  const take = Math.min(2 * used.length - 2, prev.length);
  for (let k = 0; k < take; k++) {
    for (const [s, c] of prev[k].m) lengths[s] += c;
  }
  return lengths;
}

// Canonical Huffman codes from lengths: codes[sym] is the code value (to be
// bit-reversed on emission).
function codesFromLengths(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + blCount[bits - 1]) << 1; nextCode[bits] = code; }
  const codes = new Int32Array(lengths.length);
  for (let sym = 0; sym < lengths.length; sym++) {
    const l = lengths[sym];
    if (l) { codes[sym] = nextCode[l]; nextCode[l]++; }
  }
  return codes;
}

// ---- Longest-match search (hash chains) ----
// Read 4 bytes as one little-endian word (unaligned-safe); used to extend a
// match four bytes per comparison instead of one.
function u32at(d, p) {
  return (d[p] | (d[p + 1] << 8) | (d[p + 2] << 16) | (d[p + 3] << 24)) >>> 0;
}

function findMatches(data) {
  const n = data.length;
  const mlen = new Uint16Array(n);
  const mdist = new Int32Array(n);
  const HASH_BITS = 17;
  const HASH_SIZE = 1 << HASH_BITS;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  for (let i = 0; i + MIN_MATCH <= n; i++) {
    // Math.imul is the exact 32-bit product (bits 17..31 are what the hash
    // keeps), and is faster than the float multiply.
    const h = (Math.imul(((data[i] << 8) ^ (data[i + 1] << 4) ^ data[i + 2]), 2654435761)) >>> (32 - HASH_BITS);
    let bestLen = 0;
    let bestDist = 0;
    let cand = head[h];
    let chain = 0;
    const maxPossible = Math.min(MAX_MATCH, n - i);
    while (cand >= 0) {
      const dist = i - cand;
      if (dist > WINDOW) break;
      // Chain budget shrinks once a good match is in hand. Kept moderate on
      // purpose: screenshot streams repeat so much that very long chains cost
      // far more time than the extra match length is worth (measured: 256/64/16
      // costs ~0.1% bytes vs 512/64/16 and runs ~17% faster).
      const budget = bestLen >= 128 ? 16 : bestLen >= 32 ? 64 : 256;
      if (chain >= budget) break;
      chain++;
      if (bestLen > 0 && bestLen < maxPossible && data[cand + bestLen] !== data[i + bestLen]) {
        cand = prev[cand];
        continue;
      }
      let len = 0;
      while (len + 4 <= maxPossible && u32at(data, cand + len) === u32at(data, i + len)) len += 4;
      while (len < maxPossible && data[cand + len] === data[i + len]) len++;
      if (len > bestLen) {
        bestLen = len;
        bestDist = dist;
        if (len >= maxPossible) break;
      }
      cand = prev[cand];
    }
    if (bestLen >= MIN_MATCH) { mlen[i] = bestLen; mdist[i] = bestDist; }
    prev[i] = head[h];
    head[h] = i;
  }
  return { mlen, mdist };
}

// ---- Dynamic programming optimal parse ----
// matchOptions[M] = list of [length, lengthCodeCost] for longest-match cap M.
function buildMatchOptions(lenCodeCost) {
  const options = new Array(MAX_MATCH + 1);
  for (let m = MIN_MATCH; m <= MAX_MATCH; m++) {
    const list = [];
    for (let s = 0; s < 29; s++) {
      const lo = LEN_BASE[s];
      if (lo > m) break;
      const hi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
      const len = Math.min(hi, m);
      list.push([len, lenCodeCost[len]]);
    }
    options[m] = list;
  }
  return options;
}

// Parse one block [bs, be) of data with the given per-symbol costs.
// Returns { tokens, litFreq, distFreq } where tokens is an array of
// [length, distance] pairs (length 0 = literal, value in distance slot).
function parseBlock(data, bs, be, mlen, mdist, litCost, lenCodeCost, distCodeCost, matchOptions) {
  const len = be - bs;
  const INF = 1e9;
  const dp = new Int32Array(len + 1).fill(INF);
  const choiceLen = new Int16Array(len + 1);
  const choiceDist = new Int32Array(len + 1);
  dp[0] = 0;
  for (let i = 0; i < len; i++) {
    const base = dp[i];
    if (base === INF) continue;
    // Literal.
    const lc = base + litCost[data[bs + i]];
    if (lc < dp[i + 1]) { dp[i + 1] = lc; choiceLen[i + 1] = 0; }
    // Match.
    const L = mlen[bs + i];
    if (L >= MIN_MATCH) {
      const D = mdist[bs + i];
      const maxLen = Math.min(L, len - i);
      if (maxLen >= MIN_MATCH) {
        const dc = distCodeCost[D];
        const opts = matchOptions[maxLen];
        for (let k = 0; k < opts.length; k++) {
          const mLen = opts[k][0];
          const c = base + opts[k][1] + dc;
          const j = i + mLen;
          if (c < dp[j]) { dp[j] = c; choiceLen[j] = mLen; choiceDist[j] = D; }
        }
      }
    }
  }
  // Backtrack.
  const tokens = [];
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(32);
  let j = len;
  while (j > 0) {
    const l = choiceLen[j];
    if (l === 0) {
      const b = data[bs + j - 1];
      tokens.push([0, b]);
      litFreq[b]++;
      j--;
    } else {
      const d = choiceDist[j];
      tokens.push([l, d]);
      litFreq[LEN_SYM[l]]++;
      distFreq[DIST_SYM[d]]++;
      j -= l;
    }
  }
  tokens.reverse();
  litFreq[256]++; // end of block
  return { tokens, litFreq, distFreq };
}

// Cost of emitting tokens with fixed-Huffman lengths (bits), header excluded.
function fixedCost(tokens) {
  let bits = 0;
  for (const [l, d] of tokens) {
    if (l === 0) bits += FIXED_LITLEN[d];
    else bits += FIXED_LITLEN[LEN_SYM[l]] + LEN_SYM_EXTRA[l] + FIXED_DIST[DIST_SYM[d]] + DIST_SYM_EXTRA[d];
  }
  bits += FIXED_LITLEN[256];
  return bits;
}

// RLE-encode a code-length sequence into code-length symbols (0..18) and
// return { seq, freq } where seq entries are [symbol, extraValue, extraBits].
function rleCodeLengths(lengths) {
  const seq = [];
  const freq = new Int32Array(19);
  let i = 0;
  while (i < lengths.length) {
    const v = lengths[i];
    let run = 1;
    while (i + run < lengths.length && lengths[i + run] === v) run++;
    if (v !== 0) {
      seq.push([v, 0, 0]); freq[v]++;
      let rest = run - 1;
      while (rest >= 3) {
        const take = Math.min(6, rest);
        seq.push([16, take - 3, 2]); freq[16]++;
        rest -= take;
      }
      while (rest > 0) { seq.push([v, 0, 0]); freq[v]++; rest--; }
    } else {
      let rest = run;
      while (rest >= 11) {
        const take = Math.min(138, rest);
        seq.push([18, take - 11, 7]); freq[18]++;
        rest -= take;
      }
      if (rest >= 3) { seq.push([17, rest - 3, 3]); freq[17]++; rest = 0; }
      while (rest > 0) { seq.push([0, 0, 0]); freq[0]++; rest--; }
    }
    i += run;
  }
  return { seq, freq };
}

// Emit one dynamic-Huffman block. tokens as from parseBlock; litFreq/distFreq
// are the token frequencies (end-of-block included in litFreq).
function emitDynamicBlock(bw, isFinal, tokens, litFreq, distFreq) {
  // Lengths from frequencies; guarantee at least two symbols per alphabet.
  const llFreq = Int32Array.from(litFreq);
  const ddFreq = Int32Array.from(distFreq);
  let llUsed = 0, ddUsed = 0;
  for (let i = 0; i < 288; i++) if (llFreq[i] > 0) llUsed++;
  for (let i = 0; i < 32; i++) if (ddFreq[i] > 0) ddUsed++;
  if (llUsed < 2) { for (let i = 0; i < 288 && llUsed < 2; i++) if (llFreq[i] === 0) { llFreq[i] = 1; llUsed++; } }
  if (ddUsed < 2) { for (let i = 0; i < 32 && ddUsed < 2; i++) if (ddFreq[i] === 0) { ddFreq[i] = 1; ddUsed++; } }
  const llLens = packageMergeLengths(llFreq, 15);
  const ddLens = packageMergeLengths(ddFreq, 15);
  // Trim trailing zero lengths (HLIT >= 257, HDIST >= 1).
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (llLens[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 31; i >= 1; i--) if (ddLens[i] > 0) { hdist = i + 1; break; }
  const lenSeq = [];
  for (let i = 0; i < hlit; i++) lenSeq.push(llLens[i]);
  for (let i = 0; i < hdist; i++) lenSeq.push(ddLens[i]);
  const { seq, freq } = rleCodeLengths(lenSeq);
  const clLens = packageMergeLengths(freq, 7);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLens[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  const clCodes = codesFromLengths(clLens);
  const llCodes = codesFromLengths(llLens);
  const ddCodes = codesFromLengths(ddLens);
  // Header bit cost, to compare against fixed-Huffman.
  let headerBits = 3 + 5 + 5 + 4 + hclen * 3;
  for (const [s, ev, eb] of seq) headerBits += clLens[s] + eb;
  let dynBits = headerBits;
  for (const [l, d] of tokens) {
    if (l === 0) dynBits += llLens[d];
    else dynBits += llLens[LEN_SYM[l]] + LEN_SYM_EXTRA[l] + ddLens[DIST_SYM[d]] + DIST_SYM_EXTRA[d];
  }
  dynBits += llLens[256];
  const fixBits = 3 + fixedCost(tokens);
  if (fixBits <= dynBits) {
    emitFixedBlock(bw, isFinal, tokens);
    return;
  }
  bw.writeBits(isFinal ? 1 : 0, 1);
  bw.writeBits(2, 2);
  bw.writeBits(hlit - 257, 5);
  bw.writeBits(hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.writeBits(clLens[CL_ORDER[k]], 3);
  for (const [s, ev, eb] of seq) {
    bw.writeBits(reverseBits(clCodes[s], clLens[s]), clLens[s]);
    if (eb) bw.writeBits(ev, eb);
  }
  for (const [l, d] of tokens) {
    if (l === 0) {
      bw.writeBits(reverseBits(llCodes[d], llLens[d]), llLens[d]);
    } else {
      const ls = LEN_SYM[l];
      bw.writeBits(reverseBits(llCodes[ls], llLens[ls]), llLens[ls]);
      if (LEN_SYM_EXTRA[l]) bw.writeBits(l - LEN_BASE[ls - 257], LEN_SYM_EXTRA[l]);
      const ds = DIST_SYM[d];
      bw.writeBits(reverseBits(ddCodes[ds], ddLens[ds]), ddLens[ds]);
      if (DIST_SYM_EXTRA[d]) bw.writeBits(d - DIST_BASE[ds], DIST_SYM_EXTRA[d]);
    }
  }
  bw.writeBits(reverseBits(llCodes[256], llLens[256]), llLens[256]);
}

function emitFixedBlock(bw, isFinal, tokens) {
  const llCodes = codesFromLengths(FIXED_LITLEN);
  const ddCodes = codesFromLengths(FIXED_DIST);
  bw.writeBits(isFinal ? 1 : 0, 1);
  bw.writeBits(1, 2);
  for (const [l, d] of tokens) {
    if (l === 0) {
      bw.writeBits(reverseBits(llCodes[d], FIXED_LITLEN[d]), FIXED_LITLEN[d]);
    } else {
      const ls = LEN_SYM[l];
      bw.writeBits(reverseBits(llCodes[ls], FIXED_LITLEN[ls]), FIXED_LITLEN[ls]);
      if (LEN_SYM_EXTRA[l]) bw.writeBits(l - LEN_BASE[ls - 257], LEN_SYM_EXTRA[l]);
      const ds = DIST_SYM[d];
      bw.writeBits(reverseBits(ddCodes[ds], FIXED_DIST[ds]), FIXED_DIST[ds]);
      if (DIST_SYM_EXTRA[d]) bw.writeBits(d - DIST_BASE[ds], DIST_SYM_EXTRA[d]);
    }
  }
  bw.writeBits(reverseBits(llCodes[256], FIXED_LITLEN[256]), FIXED_LITLEN[256]);
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Length code costs for a lit/len length table: cost[length] in bits.
// A symbol unused by the reference parse has length 0; it must NOT cost 0
// (a 0-bit literal/match would make the DP emit it everywhere for free, and
// the real tree would then charge full price). Price it at the 15-bit cap.
function lengthCodeCosts(llLens) {
  const c = new Int32Array(MAX_MATCH + 1);
  for (let l = MIN_MATCH; l <= MAX_MATCH; l++) c[l] = (llLens[LEN_SYM[l]] || 15) + LEN_SYM_EXTRA[l];
  return c;
}

// Distance code costs for a distance length table: cost[distance] in bits.
function distCodeCosts(ddLens) {
  const c = new Int32Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) c[d] = (ddLens[DIST_SYM[d]] || 15) + DIST_SYM_EXTRA[d];
  return c;
}

/** Optimal-parsing DEFLATE of `raw`, returned as a zlib stream. */
export function deflateOptimal(raw) {
  const n = raw.length;
  const bw = new BitWriter(n + 1024);
  bw.writeByte(0x78);
  bw.writeByte(0x9c);
  if (n === 0) {
    // One empty fixed block.
    bw.writeBits(1, 1);
    bw.writeBits(1, 2);
    const llCodes = codesFromLengths(FIXED_LITLEN);
    bw.writeBits(reverseBits(llCodes[256], FIXED_LITLEN[256]), FIXED_LITLEN[256]);
    bw.align();
    bw.writeByte(0); bw.writeByte(0); bw.writeByte(0); bw.writeByte(1);
    return bw.bytes();
  }
  const { mlen, mdist } = findMatches(raw);
  const litCostFixed = FIXED_LITLEN;
  const lenCostFixed = lengthCodeCosts(FIXED_LITLEN);
  const distCostFixed = distCodeCosts(FIXED_DIST);
  const matchOptionsFixed = buildMatchOptions(lenCostFixed);
  const blocks = Math.max(1, Math.ceil(n / BLOCK));
  for (let b = 0; b < blocks; b++) {
    const bs = b * BLOCK;
    const be = Math.min(n, bs + BLOCK);
    const isFinal = b === blocks - 1;
    // Pass 1: fixed-Huffman costs.
    const p1 = parseBlock(raw, bs, be, mlen, mdist, litCostFixed, lenCostFixed, distCostFixed, matchOptionsFixed);
    // Pass 2: dynamic lengths from pass 1, re-parse. Literal costs use the
    // same 15-bit floor for symbols pass 1 never used (see lengthCodeCosts).
    const llLens = packageMergeLengths(p1.litFreq, 15);
    const ddLens = packageMergeLengths(p1.distFreq, 15);
    const litCost = new Uint8Array(288);
    for (let i = 0; i < 288; i++) litCost[i] = llLens[i] || 15;
    const lenCost = lengthCodeCosts(llLens);
    const distCost = distCodeCosts(ddLens);
    const matchOptions = buildMatchOptions(lenCost);
    const p2 = parseBlock(raw, bs, be, mlen, mdist, litCost, lenCost, distCost, matchOptions);
    // Pass 3: dynamic lengths from pass 2, re-parse once more. Each iteration
    // tightens the fit between the parse and the code lengths (zopfli-style);
    // measured ~3.3 KB smaller over the practice set than stopping at pass 2.
    const llLens3 = packageMergeLengths(p2.litFreq, 15);
    const ddLens3 = packageMergeLengths(p2.distFreq, 15);
    const litCost3 = new Uint8Array(288);
    for (let i = 0; i < 288; i++) litCost3[i] = llLens3[i] || 15;
    const lenCost3 = lengthCodeCosts(llLens3);
    const distCost3 = distCodeCosts(ddLens3);
    const matchOptions3 = buildMatchOptions(lenCost3);
    const p3 = parseBlock(raw, bs, be, mlen, mdist, litCost3, lenCost3, distCost3, matchOptions3);
    emitDynamicBlock(bw, isFinal, p3.tokens, p3.litFreq, p3.distFreq);
  }
  bw.align();
  const adler = adler32(raw);
  bw.writeByte((adler >>> 24) & 0xff);
  bw.writeByte((adler >>> 16) & 0xff);
  bw.writeByte((adler >>> 8) & 0xff);
  bw.writeByte(adler & 0xff);
  return bw.bytes();
}
