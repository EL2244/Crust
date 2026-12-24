# Measured costs: FROST

Schnorr signatures on Ed25519, not post-quantum. Key generation has the rounds and layout of ChillDKG, without its encodings, recovery and blame. See the [page](../../ideas/ground/yardsticks.md), [yardsticks](../../code/yardsticks).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *stock*: commitments that a signer holds ahead of the message, with their nonces and the checked list.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh yardsticks 2-of-3 3-of-5 7-of-10 17-of-25` | measured, 4 | `3d415c4da0ff` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh yardsticks 67-of-100` | measured, 4 | `3d415c4da0ff` |

<a id="t2-n3-f1-suite-ed25519-stock1"></a>

## t = 2, n = 3, f = 1, suite = ed25519, stock = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-suite-ed25519-stock1"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t2-n3-f1-suite-ed25519-stock1"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-offline-t2-n3-f1-suite-ed25519-stock1"></a>bytes-offline | 64 B | 64 B | 64 B | mean | 350 |
| <a id="bytes-online-t2-n3-f1-suite-ed25519-stock1"></a>bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="coordinator-bytes-later-t2-n3-f1-suite-ed25519-stock1"></a>coordinator-bytes-later | 328 B | 328 B | 328 B | mean | 350 |
| <a id="coordinator-bytes-offline-t2-n3-f1-suite-ed25519-stock1"></a>coordinator-bytes-offline | 264 B | 264 B | 264 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-suite-ed25519-stock1"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-suite-ed25519-stock1"></a>cpu-coordinator | 242 µs | 241 µs | 243 µs | median | 350 |
| <a id="cpu-coordinator-offline-t2-n3-f1-suite-ed25519-stock1"></a>cpu-coordinator-offline | 147 µs | 147 µs | 147 µs | median | 350 |
| <a id="cpu-coordinator-online-t2-n3-f1-suite-ed25519-stock1"></a>cpu-coordinator-online | 95.4 µs | 94.9 µs | 95.5 µs | median | 350 |
| <a id="cpu-party-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party | 257 µs | 257 µs | 258 µs | median | 350 |
| <a id="cpu-party-mean-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party-mean | 254 µs | 254 µs | 254 µs | median | 350 |
| <a id="cpu-party-mean-offline-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party-mean-offline | 202 µs | 201 µs | 202 µs | median | 350 |
| <a id="cpu-party-mean-online-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party-mean-online | 52.6 µs | 52.5 µs | 52.8 µs | median | 350 |
| <a id="cpu-party-offline-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party-offline | 203 µs | 203 µs | 204 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-suite-ed25519-stock1"></a>cpu-party-online | 54.2 µs | 54 µs | 54.5 µs | median | 350 |
| <a id="in-bytes-later-t2-n3-f1-suite-ed25519-stock1"></a>in-bytes-later | 164 B | 164 B | 164 B | mean | 350 |
| <a id="in-bytes-offline-t2-n3-f1-suite-ed25519-stock1"></a>in-bytes-offline | 132 B | 132 B | 132 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-suite-ed25519-stock1"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-offline-t2-n3-f1-suite-ed25519-stock1"></a>rounds-offline | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-t2-n3-f1-suite-ed25519-stock1"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-suite-ed25519-stock1"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-suite-ed25519-stock1"></a>store | 266 B | 266 B | 266 B | mean | 7 |
| <a id="wall-t2-n3-f1-suite-ed25519-stock1"></a>wall | 503 µs | 503 µs | 504 µs | median | 350 |
| <a id="wall-first-t2-n3-f1-suite-ed25519-stock1"></a>wall-first | 521 µs | 511 µs | 527 µs | median | 7 |
| <a id="wall-offline-t2-n3-f1-suite-ed25519-stock1"></a>wall-offline | 353 µs | 353 µs | 354 µs | median | 350 |
| <a id="wall-online-t2-n3-f1-suite-ed25519-stock1"></a>wall-online | 150 µs | 150 µs | 151 µs | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-suite-ed25519-stock1"></a>wall-online-p90 | 162 µs | 148 µs | 180 µs | p90 | 350 |

<a id="t2-n3-f1-suite-ed25519-verifier-ed25519-dalek"></a>

## t = 2, n = 3, f = 1, suite = ed25519, verifier = ed25519-dalek

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-suite-ed25519-verifier-ed25519-dalek"></a>verify-time | 45.4 µs | 45.3 µs | 45.5 µs | median | 3968 |

<a id="t2-n3-f1-suite-ed25519"></a>

## t = 2, n = 3, f = 1, suite = ed25519

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t2-n3-f1-suite-ed25519"></a>bytes-keygen | 320 B | 320 B | 320 B | mean | 7 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-suite-ed25519"></a>coordinator-bytes-keygen | 2.4 kB | 2.4 kB | 2.4 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-suite-ed25519"></a>cpu-coordinator-keygen | 349 µs | 342 µs | 352 µs | median | 7 |
| <a id="cpu-party-keygen-t2-n3-f1-suite-ed25519"></a>cpu-party-keygen | 1.11 ms | 1.11 ms | 1.11 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-suite-ed25519"></a>cpu-party-mean-keygen | 1.09 ms | 1.09 ms | 1.09 ms | median | 7 |
| <a id="in-bytes-keygen-t2-n3-f1-suite-ed25519"></a>in-bytes-keygen | 800 B | 800 B | 800 B | mean | 7 |
| <a id="rounds-keygen-t2-n3-f1-suite-ed25519"></a>rounds-keygen | 2 | 2 | 2 | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-suite-ed25519"></a>verify-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-suite-ed25519"></a>verify-bytes-first | 96 B | 96 B | 96 B | mean | 1 |
| <a id="wall-keygen-t2-n3-f1-suite-ed25519"></a>wall-keygen | 1.47 ms | 1.47 ms | 1.47 ms | median | 7 |

<a id="t3-n5-f2-suite-ed25519-stock1"></a>

## t = 3, n = 5, f = 2, suite = ed25519, stock = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-suite-ed25519-stock1"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t3-n5-f2-suite-ed25519-stock1"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-offline-t3-n5-f2-suite-ed25519-stock1"></a>bytes-offline | 64 B | 64 B | 64 B | mean | 350 |
| <a id="bytes-online-t3-n5-f2-suite-ed25519-stock1"></a>bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="coordinator-bytes-later-t3-n5-f2-suite-ed25519-stock1"></a>coordinator-bytes-later | 690 B | 690 B | 690 B | mean | 350 |
| <a id="coordinator-bytes-offline-t3-n5-f2-suite-ed25519-stock1"></a>coordinator-bytes-offline | 594 B | 594 B | 594 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-suite-ed25519-stock1"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-suite-ed25519-stock1"></a>cpu-coordinator | 331 µs | 331 µs | 331 µs | median | 350 |
| <a id="cpu-coordinator-offline-t3-n5-f2-suite-ed25519-stock1"></a>cpu-coordinator-offline | 224 µs | 224 µs | 225 µs | median | 350 |
| <a id="cpu-coordinator-online-t3-n5-f2-suite-ed25519-stock1"></a>cpu-coordinator-online | 106 µs | 106 µs | 107 µs | median | 350 |
| <a id="cpu-party-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party | 344 µs | 343 µs | 344 µs | median | 350 |
| <a id="cpu-party-mean-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party-mean | 338 µs | 337 µs | 338 µs | median | 350 |
| <a id="cpu-party-mean-offline-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party-mean-offline | 276 µs | 276 µs | 276 µs | median | 350 |
| <a id="cpu-party-mean-online-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party-mean-online | 61.7 µs | 61.6 µs | 61.8 µs | median | 350 |
| <a id="cpu-party-offline-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party-offline | 279 µs | 278 µs | 279 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-suite-ed25519-stock1"></a>cpu-party-online | 65 µs | 64.8 µs | 65.2 µs | median | 350 |
| <a id="in-bytes-later-t3-n5-f2-suite-ed25519-stock1"></a>in-bytes-later | 230 B | 230 B | 230 B | mean | 350 |
| <a id="in-bytes-offline-t3-n5-f2-suite-ed25519-stock1"></a>in-bytes-offline | 198 B | 198 B | 198 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-suite-ed25519-stock1"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-offline-t3-n5-f2-suite-ed25519-stock1"></a>rounds-offline | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-t3-n5-f2-suite-ed25519-stock1"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-suite-ed25519-stock1"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-suite-ed25519-stock1"></a>store | 332 B | 332 B | 332 B | mean | 7 |
| <a id="wall-t3-n5-f2-suite-ed25519-stock1"></a>wall | 686 µs | 685 µs | 687 µs | median | 350 |
| <a id="wall-first-t3-n5-f2-suite-ed25519-stock1"></a>wall-first | 697 µs | 691 µs | 703 µs | median | 7 |
| <a id="wall-offline-t3-n5-f2-suite-ed25519-stock1"></a>wall-offline | 513 µs | 512 µs | 514 µs | median | 350 |
| <a id="wall-online-t3-n5-f2-suite-ed25519-stock1"></a>wall-online | 173 µs | 173 µs | 173 µs | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-suite-ed25519-stock1"></a>wall-online-p90 | 185 µs | 170 µs | 197 µs | p90 | 350 |

<a id="t3-n5-f2-suite-ed25519-verifier-ed25519-dalek"></a>

## t = 3, n = 5, f = 2, suite = ed25519, verifier = ed25519-dalek

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-suite-ed25519-verifier-ed25519-dalek"></a>verify-time | 45.9 µs | 45.6 µs | 46 µs | median | 3968 |

<a id="t3-n5-f2-suite-ed25519"></a>

## t = 3, n = 5, f = 2, suite = ed25519

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t3-n5-f2-suite-ed25519"></a>bytes-keygen | 416 B | 416 B | 416 B | mean | 7 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-suite-ed25519"></a>coordinator-bytes-keygen | 6.72 kB | 6.72 kB | 6.72 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-suite-ed25519"></a>cpu-coordinator-keygen | 643 µs | 611 µs | 663 µs | median | 7 |
| <a id="cpu-party-keygen-t3-n5-f2-suite-ed25519"></a>cpu-party-keygen | 1.78 ms | 1.77 ms | 1.78 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-suite-ed25519"></a>cpu-party-mean-keygen | 1.75 ms | 1.75 ms | 1.75 ms | median | 7 |
| <a id="in-bytes-keygen-t3-n5-f2-suite-ed25519"></a>in-bytes-keygen | 1.34 kB | 1.34 kB | 1.34 kB | mean | 7 |
| <a id="rounds-keygen-t3-n5-f2-suite-ed25519"></a>rounds-keygen | 2 | 2 | 2 | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-suite-ed25519"></a>verify-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-suite-ed25519"></a>verify-bytes-first | 96 B | 96 B | 96 B | mean | 1 |
| <a id="wall-keygen-t3-n5-f2-suite-ed25519"></a>wall-keygen | 2.45 ms | 2.41 ms | 2.47 ms | median | 7 |

<a id="t7-n10-f6-suite-ed25519-stock1"></a>

## t = 7, n = 10, f = 6, suite = ed25519, stock = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-suite-ed25519-stock1"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t7-n10-f6-suite-ed25519-stock1"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-offline-t7-n10-f6-suite-ed25519-stock1"></a>bytes-offline | 64 B | 64 B | 64 B | mean | 350 |
| <a id="bytes-online-t7-n10-f6-suite-ed25519-stock1"></a>bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="coordinator-bytes-later-t7-n10-f6-suite-ed25519-stock1"></a>coordinator-bytes-later | 3.46 kB | 3.46 kB | 3.46 kB | mean | 350 |
| <a id="coordinator-bytes-offline-t7-n10-f6-suite-ed25519-stock1"></a>coordinator-bytes-offline | 3.23 kB | 3.23 kB | 3.23 kB | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-suite-ed25519-stock1"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-suite-ed25519-stock1"></a>cpu-coordinator | 674 µs | 673 µs | 675 µs | median | 350 |
| <a id="cpu-coordinator-offline-t7-n10-f6-suite-ed25519-stock1"></a>cpu-coordinator-offline | 529 µs | 529 µs | 530 µs | median | 350 |
| <a id="cpu-coordinator-online-t7-n10-f6-suite-ed25519-stock1"></a>cpu-coordinator-online | 145 µs | 145 µs | 145 µs | median | 350 |
| <a id="cpu-party-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party | 673 µs | 672 µs | 673 µs | median | 350 |
| <a id="cpu-party-mean-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party-mean | 659 µs | 659 µs | 659 µs | median | 350 |
| <a id="cpu-party-mean-offline-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party-mean-offline | 564 µs | 564 µs | 564 µs | median | 350 |
| <a id="cpu-party-mean-online-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party-mean-online | 95.4 µs | 95.1 µs | 95.5 µs | median | 350 |
| <a id="cpu-party-offline-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party-offline | 568 µs | 568 µs | 569 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-suite-ed25519-stock1"></a>cpu-party-online | 104 µs | 104 µs | 105 µs | median | 350 |
| <a id="in-bytes-later-t7-n10-f6-suite-ed25519-stock1"></a>in-bytes-later | 494 B | 494 B | 494 B | mean | 350 |
| <a id="in-bytes-offline-t7-n10-f6-suite-ed25519-stock1"></a>in-bytes-offline | 462 B | 462 B | 462 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-suite-ed25519-stock1"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-offline-t7-n10-f6-suite-ed25519-stock1"></a>rounds-offline | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-t7-n10-f6-suite-ed25519-stock1"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-suite-ed25519-stock1"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-suite-ed25519-stock1"></a>store | 596 B | 596 B | 596 B | mean | 7 |
| <a id="wall-t7-n10-f6-suite-ed25519-stock1"></a>wall | 1.37 ms | 1.37 ms | 1.37 ms | median | 350 |
| <a id="wall-first-t7-n10-f6-suite-ed25519-stock1"></a>wall-first | 1.38 ms | 1.38 ms | 1.39 ms | median | 7 |
| <a id="wall-offline-t7-n10-f6-suite-ed25519-stock1"></a>wall-offline | 1.12 ms | 1.12 ms | 1.12 ms | median | 350 |
| <a id="wall-online-t7-n10-f6-suite-ed25519-stock1"></a>wall-online | 254 µs | 253 µs | 254 µs | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-suite-ed25519-stock1"></a>wall-online-p90 | 263 µs | 252 µs | 275 µs | p90 | 350 |

<a id="t7-n10-f6-suite-ed25519-verifier-ed25519-dalek"></a>

## t = 7, n = 10, f = 6, suite = ed25519, verifier = ed25519-dalek

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-suite-ed25519-verifier-ed25519-dalek"></a>verify-time | 45.7 µs | 45.5 µs | 45.8 µs | median | 3968 |

<a id="t7-n10-f6-suite-ed25519"></a>

## t = 7, n = 10, f = 6, suite = ed25519

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-suite-ed25519"></a>bytes-keygen | 704 B | 704 B | 704 B | mean | 7 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-suite-ed25519"></a>coordinator-bytes-keygen | 27.5 kB | 27.5 kB | 27.5 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-suite-ed25519"></a>cpu-coordinator-keygen | 1.5 ms | 1.49 ms | 1.5 ms | median | 7 |
| <a id="cpu-party-keygen-t7-n10-f6-suite-ed25519"></a>cpu-party-keygen | 3.5 ms | 3.49 ms | 3.5 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-suite-ed25519"></a>cpu-party-mean-keygen | 3.41 ms | 3.41 ms | 3.41 ms | median | 7 |
| <a id="in-bytes-keygen-t7-n10-f6-suite-ed25519"></a>in-bytes-keygen | 2.75 kB | 2.75 kB | 2.75 kB | mean | 7 |
| <a id="rounds-keygen-t7-n10-f6-suite-ed25519"></a>rounds-keygen | 2 | 2 | 2 | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-suite-ed25519"></a>verify-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-suite-ed25519"></a>verify-bytes-first | 96 B | 96 B | 96 B | mean | 1 |
| <a id="wall-keygen-t7-n10-f6-suite-ed25519"></a>wall-keygen | 5.03 ms | 5.02 ms | 5.05 ms | median | 7 |

<a id="t17-n25-f16-suite-ed25519-stock1"></a>

## t = 17, n = 25, f = 16, suite = ed25519, stock = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-suite-ed25519-stock1"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t17-n25-f16-suite-ed25519-stock1"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-offline-t17-n25-f16-suite-ed25519-stock1"></a>bytes-offline | 64 B | 64 B | 64 B | mean | 350 |
| <a id="bytes-online-t17-n25-f16-suite-ed25519-stock1"></a>bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="coordinator-bytes-later-t17-n25-f16-suite-ed25519-stock1"></a>coordinator-bytes-later | 19.6 kB | 19.6 kB | 19.6 kB | mean | 350 |
| <a id="coordinator-bytes-offline-t17-n25-f16-suite-ed25519-stock1"></a>coordinator-bytes-offline | 19.1 kB | 19.1 kB | 19.1 kB | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-suite-ed25519-stock1"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-suite-ed25519-stock1"></a>cpu-coordinator | 1.48 ms | 1.48 ms | 1.49 ms | median | 350 |
| <a id="cpu-coordinator-offline-t17-n25-f16-suite-ed25519-stock1"></a>cpu-coordinator-offline | 1.25 ms | 1.25 ms | 1.26 ms | median | 350 |
| <a id="cpu-coordinator-online-t17-n25-f16-suite-ed25519-stock1"></a>cpu-coordinator-online | 229 µs | 229 µs | 229 µs | median | 350 |
| <a id="cpu-party-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party | 1.52 ms | 1.52 ms | 1.53 ms | median | 350 |
| <a id="cpu-party-mean-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party-mean | 1.48 ms | 1.48 ms | 1.48 ms | median | 350 |
| <a id="cpu-party-mean-offline-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party-mean-offline | 1.3 ms | 1.3 ms | 1.3 ms | median | 350 |
| <a id="cpu-party-mean-online-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party-mean-online | 176 µs | 176 µs | 177 µs | median | 350 |
| <a id="cpu-party-offline-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party-offline | 1.32 ms | 1.32 ms | 1.33 ms | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-suite-ed25519-stock1"></a>cpu-party-online | 198 µs | 197 µs | 199 µs | median | 350 |
| <a id="in-bytes-later-t17-n25-f16-suite-ed25519-stock1"></a>in-bytes-later | 1.15 kB | 1.15 kB | 1.15 kB | mean | 350 |
| <a id="in-bytes-offline-t17-n25-f16-suite-ed25519-stock1"></a>in-bytes-offline | 1.12 kB | 1.12 kB | 1.12 kB | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-suite-ed25519-stock1"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-offline-t17-n25-f16-suite-ed25519-stock1"></a>rounds-offline | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-t17-n25-f16-suite-ed25519-stock1"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-suite-ed25519-stock1"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-suite-ed25519-stock1"></a>store | 1.26 kB | 1.26 kB | 1.26 kB | mean | 7 |
| <a id="wall-t17-n25-f16-suite-ed25519-stock1"></a>wall | 3.04 ms | 3.04 ms | 3.05 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-suite-ed25519-stock1"></a>wall-first | 3.08 ms | 3.07 ms | 3.1 ms | median | 7 |
| <a id="wall-offline-t17-n25-f16-suite-ed25519-stock1"></a>wall-offline | 2.61 ms | 2.61 ms | 2.61 ms | median | 350 |
| <a id="wall-online-t17-n25-f16-suite-ed25519-stock1"></a>wall-online | 430 µs | 430 µs | 431 µs | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-suite-ed25519-stock1"></a>wall-online-p90 | 453 µs | 425 µs | 532 µs | p90 | 350 |

<a id="t17-n25-f16-suite-ed25519-verifier-ed25519-dalek"></a>

## t = 17, n = 25, f = 16, suite = ed25519, verifier = ed25519-dalek

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-suite-ed25519-verifier-ed25519-dalek"></a>verify-time | 45 µs | 44.9 µs | 45.1 µs | median | 3968 |

<a id="t17-n25-f16-suite-ed25519"></a>

## t = 17, n = 25, f = 16, suite = ed25519

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-suite-ed25519"></a>bytes-keygen | 1.5 kB | 1.5 kB | 1.5 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-suite-ed25519"></a>coordinator-bytes-keygen | 173 kB | 173 kB | 173 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-suite-ed25519"></a>cpu-coordinator-keygen | 5.25 ms | 5.23 ms | 5.25 ms | median | 7 |
| <a id="cpu-party-keygen-t17-n25-f16-suite-ed25519"></a>cpu-party-keygen | 8.9 ms | 8.88 ms | 8.96 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-suite-ed25519"></a>cpu-party-mean-keygen | 8.45 ms | 8.43 ms | 8.48 ms | median | 7 |
| <a id="in-bytes-keygen-t17-n25-f16-suite-ed25519"></a>in-bytes-keygen | 6.91 kB | 6.91 kB | 6.91 kB | mean | 7 |
| <a id="rounds-keygen-t17-n25-f16-suite-ed25519"></a>rounds-keygen | 2 | 2 | 2 | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-suite-ed25519"></a>verify-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-suite-ed25519"></a>verify-bytes-first | 96 B | 96 B | 96 B | mean | 1 |
| <a id="wall-keygen-t17-n25-f16-suite-ed25519"></a>wall-keygen | 14.3 ms | 14.3 ms | 14.4 ms | median | 7 |

<a id="t67-n100-f66-suite-ed25519-stock1"></a>

## t = 67, n = 100, f = 66, suite = ed25519, stock = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-suite-ed25519-stock1"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t67-n100-f66-suite-ed25519-stock1"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-offline-t67-n100-f66-suite-ed25519-stock1"></a>bytes-offline | 64 B | 64 B | 64 B | mean | 350 |
| <a id="bytes-online-t67-n100-f66-suite-ed25519-stock1"></a>bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="coordinator-bytes-later-t67-n100-f66-suite-ed25519-stock1"></a>coordinator-bytes-later | 298 kB | 298 kB | 298 kB | mean | 350 |
| <a id="coordinator-bytes-offline-t67-n100-f66-suite-ed25519-stock1"></a>coordinator-bytes-offline | 296 kB | 296 kB | 296 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-suite-ed25519-stock1"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-suite-ed25519-stock1"></a>cpu-coordinator | 5.65 ms | 5.63 ms | 5.66 ms | median | 350 |
| <a id="cpu-coordinator-offline-t67-n100-f66-suite-ed25519-stock1"></a>cpu-coordinator-offline | 4.95 ms | 4.95 ms | 4.96 ms | median | 350 |
| <a id="cpu-coordinator-online-t67-n100-f66-suite-ed25519-stock1"></a>cpu-coordinator-online | 694 µs | 682 µs | 701 µs | median | 350 |
| <a id="cpu-party-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party | 5.85 ms | 5.84 ms | 5.86 ms | median | 350 |
| <a id="cpu-party-mean-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party-mean | 5.56 ms | 5.55 ms | 5.56 ms | median | 350 |
| <a id="cpu-party-mean-offline-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party-mean-offline | 4.96 ms | 4.96 ms | 4.96 ms | median | 350 |
| <a id="cpu-party-mean-online-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party-mean-online | 595 µs | 594 µs | 598 µs | median | 350 |
| <a id="cpu-party-offline-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party-offline | 5.26 ms | 5.25 ms | 5.27 ms | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-suite-ed25519-stock1"></a>cpu-party-online | 687 µs | 680 µs | 689 µs | median | 350 |
| <a id="in-bytes-later-t67-n100-f66-suite-ed25519-stock1"></a>in-bytes-later | 4.45 kB | 4.45 kB | 4.45 kB | mean | 350 |
| <a id="in-bytes-offline-t67-n100-f66-suite-ed25519-stock1"></a>in-bytes-offline | 4.42 kB | 4.42 kB | 4.42 kB | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-suite-ed25519-stock1"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-offline-t67-n100-f66-suite-ed25519-stock1"></a>rounds-offline | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-t67-n100-f66-suite-ed25519-stock1"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-suite-ed25519-stock1"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-suite-ed25519-stock1"></a>store | 4.56 kB | 4.56 kB | 4.56 kB | mean | 7 |
| <a id="wall-t67-n100-f66-suite-ed25519-stock1"></a>wall | 11.8 ms | 11.8 ms | 11.8 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-suite-ed25519-stock1"></a>wall-first | 11.9 ms | 11.7 ms | 11.9 ms | median | 7 |
| <a id="wall-offline-t67-n100-f66-suite-ed25519-stock1"></a>wall-offline | 10.4 ms | 10.4 ms | 10.5 ms | median | 350 |
| <a id="wall-online-t67-n100-f66-suite-ed25519-stock1"></a>wall-online | 1.38 ms | 1.37 ms | 1.39 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-suite-ed25519-stock1"></a>wall-online-p90 | 1.45 ms | 1.39 ms | 1.56 ms | p90 | 350 |

<a id="t67-n100-f66-suite-ed25519-verifier-ed25519-dalek"></a>

## t = 67, n = 100, f = 66, suite = ed25519, verifier = ed25519-dalek

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-suite-ed25519-verifier-ed25519-dalek"></a>verify-time | 45.5 µs | 45.4 µs | 45.7 µs | median | 3968 |

<a id="t67-n100-f66-suite-ed25519"></a>

## t = 67, n = 100, f = 66, suite = ed25519

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t67-n100-f66-suite-ed25519"></a>bytes-keygen | 5.5 kB | 5.5 kB | 5.5 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-suite-ed25519"></a>coordinator-bytes-keygen | 2.77 MB | 2.77 MB | 2.77 MB | mean | 7 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-suite-ed25519"></a>cpu-coordinator-keygen | 52.9 ms | 52.8 ms | 52.9 ms | median | 7 |
| <a id="cpu-party-keygen-t67-n100-f66-suite-ed25519"></a>cpu-party-keygen | 35.8 ms | 35.5 ms | 35.8 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-suite-ed25519"></a>cpu-party-mean-keygen | 34 ms | 34 ms | 34.1 ms | median | 7 |
| <a id="in-bytes-keygen-t67-n100-f66-suite-ed25519"></a>in-bytes-keygen | 27.7 kB | 27.7 kB | 27.7 kB | mean | 7 |
| <a id="rounds-keygen-t67-n100-f66-suite-ed25519"></a>rounds-keygen | 2 | 2 | 2 | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-suite-ed25519"></a>verify-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-suite-ed25519"></a>verify-bytes-first | 96 B | 96 B | 96 B | mean | 1 |
| <a id="wall-keygen-t67-n100-f66-suite-ed25519"></a>wall-keygen | 89.5 ms | 89.4 ms | 89.6 ms | median | 7 |
