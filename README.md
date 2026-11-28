# PNG squeeze — a smaller lossless PNG for every screenshot

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127/Kaksyeh/png-squeeze-01/competition.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Kaksyeh/png-squeeze-01/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Kaksyeh/png-squeeze-01/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Entry for the [PNG squeeze bounty](https://make.fun/bounty/png-squeeze-01-run-20261127) on make.fun: a Node 22 program that losslessly re-encodes 1280×720 RGBA screenshots as the smallest valid PNG it can — per-instance colour-type choice (palette / grey / grey+alpha / RGB / RGBA), per-row filter choice by least signed-sum, and the smallest of several zlib level-9 variants.

Run it:
```
node main.ts
```
