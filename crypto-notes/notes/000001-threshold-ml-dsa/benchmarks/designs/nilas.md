# Measured costs: Nilas

The key is short-lived, and with the first signature under it a verifier reads T signatures certifying the key. See the [page](../../ideas/test-skipped/nilas.md), [specification](../../specs/nilas.md), [nilas](../../code/nilas).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh nilas` | measured, 4 | `ea498c5e4456` |

<a id="t2-n3-f1-case-new-key-offers-made-ahead"></a>

## t = 2, n = 3, f = 1, case = new key, offers made ahead

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-case-new-key-offers-made-ahead"></a>accept | 1 | 1 | 1 | mean | 5 |
| <a id="bytes-first-t2-n3-f1-case-new-key-offers-made-ahead"></a>bytes-first | 12.6 kB | 12.6 kB | 12.6 kB | mean | 5 |
| <a id="bytes-later-t2-n3-f1-case-new-key-offers-made-ahead"></a>bytes-later | 12.6 kB | 12.6 kB | 12.6 kB | mean | 5 |
| <a id="bytes-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>bytes-offline | 4.48 kB | 4.48 kB | 4.48 kB | mean | 5 |
| <a id="bytes-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>bytes-online | 8.08 kB | 8.08 kB | 8.08 kB | mean | 5 |
| <a id="coordinator-bytes-later-t2-n3-f1-case-new-key-offers-made-ahead"></a>coordinator-bytes-later | 13.4 kB | 13.4 kB | 13.4 kB | mean | 5 |
| <a id="coordinator-bytes-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="coordinator-bytes-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>coordinator-bytes-online | 13.4 kB | 13.4 kB | 13.4 kB | mean | 5 |
| <a id="cpu-coordinator-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-coordinator | 637 µs | 619 µs | 646 µs | median | 5 |
| <a id="cpu-coordinator-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 5 |
| <a id="cpu-coordinator-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-coordinator-online | 637 µs | 619 µs | 646 µs | median | 5 |
| <a id="cpu-party-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party | 2.52 ms | 2.4 ms | 2.63 ms | median | 5 |
| <a id="cpu-party-mean-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party-mean | 2.44 ms | 2.34 ms | 2.44 ms | median | 5 |
| <a id="cpu-party-mean-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party-mean-offline | 605 µs | 605 µs | 619 µs | median | 5 |
| <a id="cpu-party-mean-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party-mean-online | 1.82 ms | 1.72 ms | 1.84 ms | median | 5 |
| <a id="cpu-party-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party-offline | 622 µs | 616 µs | 626 µs | median | 5 |
| <a id="cpu-party-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>cpu-party-online | 1.9 ms | 1.77 ms | 2 ms | median | 5 |
| <a id="in-bytes-later-t2-n3-f1-case-new-key-offers-made-ahead"></a>in-bytes-later | 6.71 kB | 6.71 kB | 6.71 kB | mean | 5 |
| <a id="in-bytes-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="in-bytes-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>in-bytes-online | 6.71 kB | 6.71 kB | 6.71 kB | mean | 5 |
| <a id="rounds-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>rounds-offline | 1 | 1 | 1 | mean | 5 |
| <a id="rounds-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>rounds-online | 3 | 3 | 3 | mean | 5 |
| <a id="wall-t2-n3-f1-case-new-key-offers-made-ahead"></a>wall | 3.16 ms | 3.07 ms | 3.25 ms | median | 5 |
| <a id="wall-first-t2-n3-f1-case-new-key-offers-made-ahead"></a>wall-first | 3.16 ms | 3.07 ms | 3.25 ms | median | 5 |
| <a id="wall-offline-t2-n3-f1-case-new-key-offers-made-ahead"></a>wall-offline | 622 µs | 616 µs | 626 µs | median | 5 |
| <a id="wall-online-t2-n3-f1-case-new-key-offers-made-ahead"></a>wall-online | 2.54 ms | 2.43 ms | 2.62 ms | median | 5 |

<a id="t2-n3-f1-case-whole-life-of-a-key"></a>

## t = 2, n = 3, f = 1, case = whole life of a key

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-case-whole-life-of-a-key"></a>accept | 1 | 1 | 1 | mean | 4479 |
| <a id="bytes-later-t2-n3-f1-case-whole-life-of-a-key"></a>bytes-later | 4.72 kB | 4.72 kB | 4.72 kB | mean | 4478 |
| <a id="bytes-with-keygen-t2-n3-f1-case-whole-life-of-a-key"></a>bytes-with-keygen | 4.72 kB | 4.72 kB | 4.72 kB | mean | 4478 |
| <a id="rounds-online-t2-n3-f1-case-whole-life-of-a-key"></a>rounds-online | 2 | 2 | 2 | mean | 4478 |
| <a id="signatures-per-key-t2-n3-f1-case-whole-life-of-a-key"></a>signatures-per-key | 4,478 | 4,478 | 4,478 | mean | 1 |

<a id="t2-n3-f1"></a>

## t = 2, n = 3, f = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1"></a>accept | 0.999 | 0.995 | 1 | mean | 1001 |
| <a id="bytes-first-t2-n3-f1"></a>bytes-first | 4.72 kB | 4.72 kB | 4.72 kB | mean | 5 |
| <a id="bytes-keygen-t2-n3-f1"></a>bytes-keygen | 7.84 kB | 7.84 kB | 7.84 kB | mean | 5 |
| <a id="bytes-later-t2-n3-f1"></a>bytes-later | 4.72 kB | 4.72 kB | 4.74 kB | mean | 1000 |
| <a id="bytes-offline-t2-n3-f1"></a>bytes-offline | 1.79 kB | 1.79 kB | 1.79 kB | mean | 1000 |
| <a id="bytes-online-t2-n3-f1"></a>bytes-online | 2.93 kB | 2.93 kB | 2.95 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t2-n3-f1"></a>coordinator-bytes-keygen | 9.38 kB | 9.38 kB | 9.38 kB | mean | 5 |
| <a id="coordinator-bytes-later-t2-n3-f1"></a>coordinator-bytes-later | 4.04 kB | 4.03 kB | 4.05 kB | mean | 1000 |
| <a id="coordinator-bytes-offline-t2-n3-f1"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="coordinator-bytes-online-t2-n3-f1"></a>coordinator-bytes-online | 4.04 kB | 4.03 kB | 4.05 kB | mean | 1000 |
| <a id="cpu-coordinator-t2-n3-f1"></a>cpu-coordinator | 241 µs | 241 µs | 244 µs | median | 1000 |
| <a id="cpu-coordinator-keygen-t2-n3-f1"></a>cpu-coordinator-keygen | 427 µs | 400 µs | 462 µs | median | 5 |
| <a id="cpu-coordinator-offline-t2-n3-f1"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 1000 |
| <a id="cpu-coordinator-online-t2-n3-f1"></a>cpu-coordinator-online | 241 µs | 241 µs | 244 µs | median | 1000 |
| <a id="cpu-party-t2-n3-f1"></a>cpu-party | 1.45 ms | 1.45 ms | 1.46 ms | median | 1000 |
| <a id="cpu-party-keygen-t2-n3-f1"></a>cpu-party-keygen | 1.12 ms | 1.1 ms | 1.17 ms | median | 5 |
| <a id="cpu-party-mean-t2-n3-f1"></a>cpu-party-mean | 1.44 ms | 1.44 ms | 1.44 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t2-n3-f1"></a>cpu-party-mean-keygen | 1 ms | 995 µs | 1.04 ms | median | 5 |
| <a id="cpu-party-mean-offline-t2-n3-f1"></a>cpu-party-mean-offline | 1.28 ms | 1.28 ms | 1.28 ms | median | 1000 |
| <a id="cpu-party-mean-online-t2-n3-f1"></a>cpu-party-mean-online | 155 µs | 155 µs | 155 µs | median | 1000 |
| <a id="cpu-party-offline-t2-n3-f1"></a>cpu-party-offline | 1.29 ms | 1.28 ms | 1.29 ms | median | 1000 |
| <a id="cpu-party-online-t2-n3-f1"></a>cpu-party-online | 167 µs | 166 µs | 167 µs | median | 1000 |
| <a id="in-bytes-keygen-t2-n3-f1"></a>in-bytes-keygen | 4.69 kB | 4.69 kB | 4.69 kB | mean | 5 |
| <a id="in-bytes-later-t2-n3-f1"></a>in-bytes-later | 2.02 kB | 2.02 kB | 2.03 kB | mean | 1000 |
| <a id="in-bytes-offline-t2-n3-f1"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="in-bytes-online-t2-n3-f1"></a>in-bytes-online | 2.02 kB | 2.02 kB | 2.03 kB | mean | 1000 |
| <a id="rounds-keygen-t2-n3-f1"></a>rounds-keygen | 3 | 3 | 3 | mean | 5 |
| <a id="rounds-offline-t2-n3-f1"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t2-n3-f1"></a>rounds-online | 2 | 2 | 2.02 | mean | 1000 |
| <a id="rounds-online-p90-t2-n3-f1"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 1000 |
| <a id="store-t2-n3-f1"></a>store | 17.8 kB | 17.8 kB | 17.8 kB | mean | 5 |
| <a id="verify-bytes-t2-n3-f1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1"></a>verify-bytes-first | 11.9 kB | 11.9 kB | 11.9 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="verify-time-first-t2-n3-f1"></a>verify-time-first | 313 µs | 313 µs | 314 µs | median | 496 |
| <a id="wall-t2-n3-f1"></a>wall | 1.7 ms | 1.7 ms | 1.71 ms | median | 1000 |
| <a id="wall-first-t2-n3-f1"></a>wall-first | 1.73 ms | 1.71 ms | 1.76 ms | median | 5 |
| <a id="wall-keygen-t2-n3-f1"></a>wall-keygen | 1.65 ms | 1.5 ms | 1.66 ms | median | 5 |
| <a id="wall-offline-t2-n3-f1"></a>wall-offline | 1.29 ms | 1.29 ms | 1.29 ms | median | 1000 |
| <a id="wall-online-t2-n3-f1"></a>wall-online | 408 µs | 408 µs | 411 µs | median | 1000 |
| <a id="wall-online-p90-t2-n3-f1"></a>wall-online-p90 | 423 µs | 406 µs | 3.25 ms | p90 | 1000 |

<a id="t3-n5-f2-case-new-key-offers-made-ahead"></a>

## t = 3, n = 5, f = 2, case = new key, offers made ahead

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-case-new-key-offers-made-ahead"></a>accept | 1 | 1 | 1 | mean | 5 |
| <a id="bytes-first-t3-n5-f2-case-new-key-offers-made-ahead"></a>bytes-first | 12.6 kB | 12.6 kB | 12.6 kB | mean | 5 |
| <a id="bytes-later-t3-n5-f2-case-new-key-offers-made-ahead"></a>bytes-later | 12.6 kB | 12.6 kB | 12.6 kB | mean | 5 |
| <a id="bytes-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>bytes-offline | 4.48 kB | 4.48 kB | 4.48 kB | mean | 5 |
| <a id="bytes-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>bytes-online | 8.08 kB | 8.08 kB | 8.08 kB | mean | 5 |
| <a id="coordinator-bytes-later-t3-n5-f2-case-new-key-offers-made-ahead"></a>coordinator-bytes-later | 20.8 kB | 20.8 kB | 20.8 kB | mean | 5 |
| <a id="coordinator-bytes-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="coordinator-bytes-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>coordinator-bytes-online | 20.8 kB | 20.8 kB | 20.8 kB | mean | 5 |
| <a id="cpu-coordinator-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-coordinator | 785 µs | 777 µs | 805 µs | median | 5 |
| <a id="cpu-coordinator-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 5 |
| <a id="cpu-coordinator-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-coordinator-online | 785 µs | 777 µs | 805 µs | median | 5 |
| <a id="cpu-party-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party | 2.76 ms | 2.64 ms | 2.82 ms | median | 5 |
| <a id="cpu-party-mean-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party-mean | 2.48 ms | 2.46 ms | 2.55 ms | median | 5 |
| <a id="cpu-party-mean-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party-mean-offline | 610 µs | 610 µs | 615 µs | median | 5 |
| <a id="cpu-party-mean-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party-mean-online | 1.86 ms | 1.84 ms | 1.94 ms | median | 5 |
| <a id="cpu-party-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party-offline | 617 µs | 615 µs | 621 µs | median | 5 |
| <a id="cpu-party-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>cpu-party-online | 2.11 ms | 2.02 ms | 2.22 ms | median | 5 |
| <a id="in-bytes-later-t3-n5-f2-case-new-key-offers-made-ahead"></a>in-bytes-later | 6.93 kB | 6.93 kB | 6.93 kB | mean | 5 |
| <a id="in-bytes-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="in-bytes-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>in-bytes-online | 6.93 kB | 6.93 kB | 6.93 kB | mean | 5 |
| <a id="rounds-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>rounds-offline | 1 | 1 | 1 | mean | 5 |
| <a id="rounds-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>rounds-online | 3 | 3 | 3 | mean | 5 |
| <a id="wall-t3-n5-f2-case-new-key-offers-made-ahead"></a>wall | 3.61 ms | 3.44 ms | 3.72 ms | median | 5 |
| <a id="wall-first-t3-n5-f2-case-new-key-offers-made-ahead"></a>wall-first | 3.61 ms | 3.44 ms | 3.72 ms | median | 5 |
| <a id="wall-offline-t3-n5-f2-case-new-key-offers-made-ahead"></a>wall-offline | 617 µs | 615 µs | 621 µs | median | 5 |
| <a id="wall-online-t3-n5-f2-case-new-key-offers-made-ahead"></a>wall-online | 2.96 ms | 2.83 ms | 3.1 ms | median | 5 |

<a id="t3-n5-f2-case-whole-life-of-a-key"></a>

## t = 3, n = 5, f = 2, case = whole life of a key

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-case-whole-life-of-a-key"></a>accept | 0.997 | 0.997 | 0.997 | mean | 4483 |
| <a id="bytes-later-t3-n5-f2-case-whole-life-of-a-key"></a>bytes-later | 4.73 kB | 4.73 kB | 4.73 kB | mean | 4471 |
| <a id="bytes-with-keygen-t3-n5-f2-case-whole-life-of-a-key"></a>bytes-with-keygen | 4.73 kB | 4.73 kB | 4.73 kB | mean | 4471 |
| <a id="rounds-online-t3-n5-f2-case-whole-life-of-a-key"></a>rounds-online | 2.01 | 2.01 | 2.01 | mean | 4471 |
| <a id="signatures-per-key-t3-n5-f2-case-whole-life-of-a-key"></a>signatures-per-key | 4,471 | 4,471 | 4,471 | mean | 1 |

<a id="t3-n5-f2"></a>

## t = 3, n = 5, f = 2

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2"></a>accept | 0.998 | 0.99 | 1 | mean | 1002 |
| <a id="bytes-first-t3-n5-f2"></a>bytes-first | 4.72 kB | 4.72 kB | 4.72 kB | mean | 5 |
| <a id="bytes-keygen-t3-n5-f2"></a>bytes-keygen | 7.84 kB | 7.84 kB | 7.84 kB | mean | 5 |
| <a id="bytes-later-t3-n5-f2"></a>bytes-later | 4.73 kB | 4.72 kB | 4.77 kB | mean | 1000 |
| <a id="bytes-offline-t3-n5-f2"></a>bytes-offline | 1.79 kB | 1.79 kB | 1.79 kB | mean | 1000 |
| <a id="bytes-online-t3-n5-f2"></a>bytes-online | 2.94 kB | 2.93 kB | 2.98 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t3-n5-f2"></a>coordinator-bytes-keygen | 14.4 kB | 14.4 kB | 14.4 kB | mean | 5 |
| <a id="coordinator-bytes-later-t3-n5-f2"></a>coordinator-bytes-later | 6.4 kB | 6.39 kB | 6.45 kB | mean | 1000 |
| <a id="coordinator-bytes-offline-t3-n5-f2"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="coordinator-bytes-online-t3-n5-f2"></a>coordinator-bytes-online | 6.4 kB | 6.39 kB | 6.45 kB | mean | 1000 |
| <a id="cpu-coordinator-t3-n5-f2"></a>cpu-coordinator | 257 µs | 257 µs | 259 µs | median | 1000 |
| <a id="cpu-coordinator-keygen-t3-n5-f2"></a>cpu-coordinator-keygen | 554 µs | 548 µs | 560 µs | median | 5 |
| <a id="cpu-coordinator-offline-t3-n5-f2"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 1000 |
| <a id="cpu-coordinator-online-t3-n5-f2"></a>cpu-coordinator-online | 257 µs | 257 µs | 259 µs | median | 1000 |
| <a id="cpu-party-t3-n5-f2"></a>cpu-party | 1.45 ms | 1.45 ms | 1.46 ms | median | 1000 |
| <a id="cpu-party-keygen-t3-n5-f2"></a>cpu-party-keygen | 1.27 ms | 1.22 ms | 1.42 ms | median | 5 |
| <a id="cpu-party-mean-t3-n5-f2"></a>cpu-party-mean | 1.44 ms | 1.44 ms | 1.44 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t3-n5-f2"></a>cpu-party-mean-keygen | 1.04 ms | 1.03 ms | 1.12 ms | median | 5 |
| <a id="cpu-party-mean-offline-t3-n5-f2"></a>cpu-party-mean-offline | 1.28 ms | 1.28 ms | 1.28 ms | median | 1000 |
| <a id="cpu-party-mean-online-t3-n5-f2"></a>cpu-party-mean-online | 159 µs | 159 µs | 159 µs | median | 1000 |
| <a id="cpu-party-offline-t3-n5-f2"></a>cpu-party-offline | 1.28 ms | 1.28 ms | 1.28 ms | median | 1000 |
| <a id="cpu-party-online-t3-n5-f2"></a>cpu-party-online | 177 µs | 177 µs | 178 µs | median | 1000 |
| <a id="in-bytes-keygen-t3-n5-f2"></a>in-bytes-keygen | 4.8 kB | 4.8 kB | 4.8 kB | mean | 5 |
| <a id="in-bytes-later-t3-n5-f2"></a>in-bytes-later | 2.13 kB | 2.13 kB | 2.15 kB | mean | 1000 |
| <a id="in-bytes-offline-t3-n5-f2"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="in-bytes-online-t3-n5-f2"></a>in-bytes-online | 2.13 kB | 2.13 kB | 2.15 kB | mean | 1000 |
| <a id="rounds-keygen-t3-n5-f2"></a>rounds-keygen | 3 | 3 | 3 | mean | 5 |
| <a id="rounds-offline-t3-n5-f2"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t3-n5-f2"></a>rounds-online | 2.01 | 2 | 2.03 | mean | 1000 |
| <a id="rounds-online-p90-t3-n5-f2"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 1000 |
| <a id="store-t3-n5-f2"></a>store | 21.7 kB | 21.7 kB | 21.7 kB | mean | 5 |
| <a id="verify-bytes-t3-n5-f2"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2"></a>verify-bytes-first | 15.2 kB | 15.2 kB | 15.2 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="verify-time-first-t3-n5-f2"></a>verify-time-first | 421 µs | 420 µs | 421 µs | median | 496 |
| <a id="wall-t3-n5-f2"></a>wall | 1.72 ms | 1.72 ms | 1.72 ms | median | 1000 |
| <a id="wall-first-t3-n5-f2"></a>wall-first | 1.73 ms | 1.73 ms | 1.74 ms | median | 5 |
| <a id="wall-keygen-t3-n5-f2"></a>wall-keygen | 1.86 ms | 1.77 ms | 1.98 ms | median | 5 |
| <a id="wall-offline-t3-n5-f2"></a>wall-offline | 1.29 ms | 1.29 ms | 1.29 ms | median | 1000 |
| <a id="wall-online-t3-n5-f2"></a>wall-online | 435 µs | 434 µs | 437 µs | median | 1000 |
| <a id="wall-online-p90-t3-n5-f2"></a>wall-online-p90 | 447 µs | 434 µs | 3.87 ms | p90 | 1000 |

<a id="t7-n10-f6-case-new-key-offers-made-ahead"></a>

## t = 7, n = 10, f = 6, case = new key, offers made ahead

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-case-new-key-offers-made-ahead"></a>accept | 1 | 1 | 1 | mean | 5 |
| <a id="bytes-first-t7-n10-f6-case-new-key-offers-made-ahead"></a>bytes-first | 12.9 kB | 12.9 kB | 12.9 kB | mean | 5 |
| <a id="bytes-later-t7-n10-f6-case-new-key-offers-made-ahead"></a>bytes-later | 12.9 kB | 12.9 kB | 12.9 kB | mean | 5 |
| <a id="bytes-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>bytes-offline | 4.48 kB | 4.48 kB | 4.48 kB | mean | 5 |
| <a id="bytes-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>bytes-online | 8.46 kB | 8.46 kB | 8.46 kB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-case-new-key-offers-made-ahead"></a>coordinator-bytes-later | 57.5 kB | 57.5 kB | 57.5 kB | mean | 5 |
| <a id="coordinator-bytes-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="coordinator-bytes-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>coordinator-bytes-online | 57.5 kB | 57.5 kB | 57.5 kB | mean | 5 |
| <a id="cpu-coordinator-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-coordinator | 1.4 ms | 1.39 ms | 1.42 ms | median | 5 |
| <a id="cpu-coordinator-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 5 |
| <a id="cpu-coordinator-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-coordinator-online | 1.4 ms | 1.39 ms | 1.42 ms | median | 5 |
| <a id="cpu-party-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party | 3.19 ms | 2.66 ms | 3.46 ms | median | 5 |
| <a id="cpu-party-mean-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party-mean | 2.58 ms | 2.45 ms | 2.69 ms | median | 5 |
| <a id="cpu-party-mean-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party-mean-offline | 608 µs | 606 µs | 609 µs | median | 5 |
| <a id="cpu-party-mean-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party-mean-online | 1.97 ms | 1.84 ms | 2.08 ms | median | 5 |
| <a id="cpu-party-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party-offline | 625 µs | 623 µs | 629 µs | median | 5 |
| <a id="cpu-party-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>cpu-party-online | 2.58 ms | 2.05 ms | 2.84 ms | median | 5 |
| <a id="in-bytes-later-t7-n10-f6-case-new-key-offers-made-ahead"></a>in-bytes-later | 8.22 kB | 8.22 kB | 8.22 kB | mean | 5 |
| <a id="in-bytes-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="in-bytes-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>in-bytes-online | 8.22 kB | 8.22 kB | 8.22 kB | mean | 5 |
| <a id="rounds-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>rounds-offline | 1 | 1 | 1 | mean | 5 |
| <a id="rounds-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>rounds-online | 3 | 3 | 3 | mean | 5 |
| <a id="wall-t7-n10-f6-case-new-key-offers-made-ahead"></a>wall | 4.68 ms | 4.09 ms | 4.93 ms | median | 5 |
| <a id="wall-first-t7-n10-f6-case-new-key-offers-made-ahead"></a>wall-first | 4.68 ms | 4.09 ms | 4.93 ms | median | 5 |
| <a id="wall-offline-t7-n10-f6-case-new-key-offers-made-ahead"></a>wall-offline | 625 µs | 623 µs | 629 µs | median | 5 |
| <a id="wall-online-t7-n10-f6-case-new-key-offers-made-ahead"></a>wall-online | 4.06 ms | 3.47 ms | 4.31 ms | median | 5 |

<a id="t7-n10-f6-case-whole-life-of-a-key"></a>

## t = 7, n = 10, f = 6, case = whole life of a key

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-case-whole-life-of-a-key"></a>accept | 0.997 | 0.997 | 0.997 | mean | 13439 |
| <a id="bytes-later-t7-n10-f6-case-whole-life-of-a-key"></a>bytes-later | 5.12 kB | 5.12 kB | 5.12 kB | mean | 13402 |
| <a id="bytes-with-keygen-t7-n10-f6-case-whole-life-of-a-key"></a>bytes-with-keygen | 5.12 kB | 5.12 kB | 5.12 kB | mean | 13402 |
| <a id="rounds-online-t7-n10-f6-case-whole-life-of-a-key"></a>rounds-online | 2.01 | 2.01 | 2.01 | mean | 13402 |
| <a id="signatures-per-key-t7-n10-f6-case-whole-life-of-a-key"></a>signatures-per-key | 4,467 | 4,444 | 4,481 | mean | 3 |

<a id="t7-n10-f6"></a>

## t = 7, n = 10, f = 6

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6"></a>accept | 0.996 | 0.98 | 1 | mean | 1004 |
| <a id="bytes-first-t7-n10-f6"></a>bytes-first | 5.1 kB | 5.1 kB | 5.1 kB | mean | 5 |
| <a id="bytes-keygen-t7-n10-f6"></a>bytes-keygen | 7.84 kB | 7.84 kB | 7.84 kB | mean | 5 |
| <a id="bytes-later-t7-n10-f6"></a>bytes-later | 5.12 kB | 5.1 kB | 5.21 kB | mean | 1000 |
| <a id="bytes-offline-t7-n10-f6"></a>bytes-offline | 2.18 kB | 2.18 kB | 2.18 kB | mean | 1000 |
| <a id="bytes-online-t7-n10-f6"></a>bytes-online | 2.95 kB | 2.93 kB | 3.03 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t7-n10-f6"></a>coordinator-bytes-keygen | 36.8 kB | 36.8 kB | 36.8 kB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6"></a>coordinator-bytes-later | 20.8 kB | 20.7 kB | 21.1 kB | mean | 1000 |
| <a id="coordinator-bytes-offline-t7-n10-f6"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="coordinator-bytes-online-t7-n10-f6"></a>coordinator-bytes-online | 20.8 kB | 20.7 kB | 21.1 kB | mean | 1000 |
| <a id="cpu-coordinator-t7-n10-f6"></a>cpu-coordinator | 337 µs | 336 µs | 338 µs | median | 1000 |
| <a id="cpu-coordinator-keygen-t7-n10-f6"></a>cpu-coordinator-keygen | 1.08 ms | 1.07 ms | 1.11 ms | median | 5 |
| <a id="cpu-coordinator-offline-t7-n10-f6"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 1000 |
| <a id="cpu-coordinator-online-t7-n10-f6"></a>cpu-coordinator-online | 337 µs | 336 µs | 338 µs | median | 1000 |
| <a id="cpu-party-t7-n10-f6"></a>cpu-party | 1.5 ms | 1.5 ms | 1.5 ms | median | 1000 |
| <a id="cpu-party-keygen-t7-n10-f6"></a>cpu-party-keygen | 1.78 ms | 1.13 ms | 2 ms | median | 5 |
| <a id="cpu-party-mean-t7-n10-f6"></a>cpu-party-mean | 1.46 ms | 1.46 ms | 1.46 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t7-n10-f6"></a>cpu-party-mean-keygen | 1.14 ms | 985 µs | 1.21 ms | median | 5 |
| <a id="cpu-party-mean-offline-t7-n10-f6"></a>cpu-party-mean-offline | 1.27 ms | 1.27 ms | 1.27 ms | median | 1000 |
| <a id="cpu-party-mean-online-t7-n10-f6"></a>cpu-party-mean-online | 182 µs | 181 µs | 182 µs | median | 1000 |
| <a id="cpu-party-offline-t7-n10-f6"></a>cpu-party-offline | 1.28 ms | 1.28 ms | 1.28 ms | median | 1000 |
| <a id="cpu-party-online-t7-n10-f6"></a>cpu-party-online | 219 µs | 219 µs | 220 µs | median | 1000 |
| <a id="in-bytes-keygen-t7-n10-f6"></a>in-bytes-keygen | 5.26 kB | 5.26 kB | 5.26 kB | mean | 5 |
| <a id="in-bytes-later-t7-n10-f6"></a>in-bytes-later | 2.97 kB | 2.96 kB | 3.02 kB | mean | 1000 |
| <a id="in-bytes-offline-t7-n10-f6"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="in-bytes-online-t7-n10-f6"></a>in-bytes-online | 2.97 kB | 2.96 kB | 3.02 kB | mean | 1000 |
| <a id="rounds-keygen-t7-n10-f6"></a>rounds-keygen | 3 | 3 | 3 | mean | 5 |
| <a id="rounds-offline-t7-n10-f6"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t7-n10-f6"></a>rounds-online | 2.01 | 2 | 2.06 | mean | 1000 |
| <a id="rounds-online-p90-t7-n10-f6"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 1000 |
| <a id="store-t7-n10-f6"></a>store | 31.4 kB | 31.4 kB | 31.4 kB | mean | 5 |
| <a id="verify-bytes-t7-n10-f6"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6"></a>verify-bytes-first | 28.4 kB | 28.4 kB | 28.4 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="verify-time-first-t7-n10-f6"></a>verify-time-first | 848 µs | 847 µs | 849 µs | median | 248 |
| <a id="wall-t7-n10-f6"></a>wall | 1.85 ms | 1.85 ms | 1.85 ms | median | 1000 |
| <a id="wall-first-t7-n10-f6"></a>wall-first | 1.87 ms | 1.86 ms | 1.9 ms | median | 5 |
| <a id="wall-keygen-t7-n10-f6"></a>wall-keygen | 2.88 ms | 2.29 ms | 3.09 ms | median | 5 |
| <a id="wall-offline-t7-n10-f6"></a>wall-offline | 1.29 ms | 1.29 ms | 1.29 ms | median | 1000 |
| <a id="wall-online-t7-n10-f6"></a>wall-online | 557 µs | 555 µs | 558 µs | median | 1000 |
| <a id="wall-online-p90-t7-n10-f6"></a>wall-online-p90 | 568 µs | 555 µs | 6.36 ms | p90 | 1000 |

<a id="t17-n25-f16-case-new-key-offers-made-ahead"></a>

## t = 17, n = 25, f = 16, case = new key, offers made ahead

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-case-new-key-offers-made-ahead"></a>accept | 1 | 1 | 1 | mean | 5 |
| <a id="bytes-first-t17-n25-f16-case-new-key-offers-made-ahead"></a>bytes-first | 12.9 kB | 12.9 kB | 12.9 kB | mean | 5 |
| <a id="bytes-later-t17-n25-f16-case-new-key-offers-made-ahead"></a>bytes-later | 12.9 kB | 12.9 kB | 12.9 kB | mean | 5 |
| <a id="bytes-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>bytes-offline | 4.48 kB | 4.48 kB | 4.48 kB | mean | 5 |
| <a id="bytes-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>bytes-online | 8.46 kB | 8.46 kB | 8.46 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-case-new-key-offers-made-ahead"></a>coordinator-bytes-later | 178 kB | 178 kB | 178 kB | mean | 5 |
| <a id="coordinator-bytes-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="coordinator-bytes-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>coordinator-bytes-online | 178 kB | 178 kB | 178 kB | mean | 5 |
| <a id="cpu-coordinator-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-coordinator | 2.94 ms | 2.93 ms | 2.94 ms | median | 5 |
| <a id="cpu-coordinator-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 5 |
| <a id="cpu-coordinator-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-coordinator-online | 2.94 ms | 2.93 ms | 2.94 ms | median | 5 |
| <a id="cpu-party-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party | 3.29 ms | 3.28 ms | 3.32 ms | median | 5 |
| <a id="cpu-party-mean-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party-mean | 2.79 ms | 2.73 ms | 2.79 ms | median | 5 |
| <a id="cpu-party-mean-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party-mean-offline | 603 µs | 602 µs | 603 µs | median | 5 |
| <a id="cpu-party-mean-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party-mean-online | 2.18 ms | 2.13 ms | 2.19 ms | median | 5 |
| <a id="cpu-party-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party-offline | 652 µs | 631 µs | 660 µs | median | 5 |
| <a id="cpu-party-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>cpu-party-online | 2.71 ms | 2.67 ms | 2.72 ms | median | 5 |
| <a id="in-bytes-later-t17-n25-f16-case-new-key-offers-made-ahead"></a>in-bytes-later | 10.5 kB | 10.5 kB | 10.5 kB | mean | 5 |
| <a id="in-bytes-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="in-bytes-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>in-bytes-online | 10.5 kB | 10.5 kB | 10.5 kB | mean | 5 |
| <a id="rounds-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>rounds-offline | 1 | 1 | 1 | mean | 5 |
| <a id="rounds-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>rounds-online | 3 | 3 | 3 | mean | 5 |
| <a id="wall-t17-n25-f16-case-new-key-offers-made-ahead"></a>wall | 6.42 ms | 6.37 ms | 6.48 ms | median | 5 |
| <a id="wall-first-t17-n25-f16-case-new-key-offers-made-ahead"></a>wall-first | 6.42 ms | 6.37 ms | 6.48 ms | median | 5 |
| <a id="wall-offline-t17-n25-f16-case-new-key-offers-made-ahead"></a>wall-offline | 652 µs | 631 µs | 660 µs | median | 5 |
| <a id="wall-online-t17-n25-f16-case-new-key-offers-made-ahead"></a>wall-online | 5.75 ms | 5.74 ms | 5.77 ms | median | 5 |

<a id="t17-n25-f16-case-whole-life-of-a-key"></a>

## t = 17, n = 25, f = 16, case = whole life of a key

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-case-whole-life-of-a-key"></a>accept | 0.992 | 0.99 | 0.995 | mean | 6706 |
| <a id="bytes-later-t17-n25-f16-case-whole-life-of-a-key"></a>bytes-later | 5.14 kB | 5.13 kB | 5.16 kB | mean | 6655 |
| <a id="bytes-with-keygen-t17-n25-f16-case-whole-life-of-a-key"></a>bytes-with-keygen | 5.15 kB | 5.13 kB | 5.16 kB | mean | 6655 |
| <a id="rounds-online-t17-n25-f16-case-whole-life-of-a-key"></a>rounds-online | 2.02 | 2.01 | 2.03 | mean | 6655 |
| <a id="signatures-per-key-t17-n25-f16-case-whole-life-of-a-key"></a>signatures-per-key | 2,218 | 2,202 | 2,236 | mean | 3 |

<a id="t17-n25-f16"></a>

## t = 17, n = 25, f = 16

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16"></a>accept | 0.995 | 0.99 | 1 | mean | 1005 |
| <a id="bytes-first-t17-n25-f16"></a>bytes-first | 5.1 kB | 5.1 kB | 5.1 kB | mean | 5 |
| <a id="bytes-keygen-t17-n25-f16"></a>bytes-keygen | 7.84 kB | 7.84 kB | 7.84 kB | mean | 5 |
| <a id="bytes-later-t17-n25-f16"></a>bytes-later | 5.13 kB | 5.1 kB | 5.16 kB | mean | 1000 |
| <a id="bytes-offline-t17-n25-f16"></a>bytes-offline | 2.18 kB | 2.18 kB | 2.18 kB | mean | 1000 |
| <a id="bytes-online-t17-n25-f16"></a>bytes-online | 2.95 kB | 2.93 kB | 2.98 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t17-n25-f16"></a>coordinator-bytes-keygen | 109 kB | 109 kB | 109 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16"></a>coordinator-bytes-later | 69.7 kB | 69.4 kB | 70.1 kB | mean | 1000 |
| <a id="coordinator-bytes-offline-t17-n25-f16"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="coordinator-bytes-online-t17-n25-f16"></a>coordinator-bytes-online | 69.7 kB | 69.4 kB | 70.1 kB | mean | 1000 |
| <a id="cpu-coordinator-t17-n25-f16"></a>cpu-coordinator | 572 µs | 569 µs | 582 µs | median | 1000 |
| <a id="cpu-coordinator-keygen-t17-n25-f16"></a>cpu-coordinator-keygen | 2.4 ms | 2.39 ms | 2.44 ms | median | 5 |
| <a id="cpu-coordinator-offline-t17-n25-f16"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 1000 |
| <a id="cpu-coordinator-online-t17-n25-f16"></a>cpu-coordinator-online | 572 µs | 569 µs | 582 µs | median | 1000 |
| <a id="cpu-party-t17-n25-f16"></a>cpu-party | 1.61 ms | 1.61 ms | 1.61 ms | median | 1000 |
| <a id="cpu-party-keygen-t17-n25-f16"></a>cpu-party-keygen | 1.76 ms | 1.72 ms | 1.77 ms | median | 5 |
| <a id="cpu-party-mean-t17-n25-f16"></a>cpu-party-mean | 1.54 ms | 1.54 ms | 1.54 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t17-n25-f16"></a>cpu-party-mean-keygen | 1.23 ms | 1.19 ms | 1.24 ms | median | 5 |
| <a id="cpu-party-mean-offline-t17-n25-f16"></a>cpu-party-mean-offline | 1.27 ms | 1.27 ms | 1.27 ms | median | 1000 |
| <a id="cpu-party-mean-online-t17-n25-f16"></a>cpu-party-mean-online | 270 µs | 270 µs | 270 µs | median | 1000 |
| <a id="cpu-party-offline-t17-n25-f16"></a>cpu-party-offline | 1.29 ms | 1.29 ms | 1.29 ms | median | 1000 |
| <a id="cpu-party-online-t17-n25-f16"></a>cpu-party-online | 319 µs | 317 µs | 321 µs | median | 1000 |
| <a id="in-bytes-keygen-t17-n25-f16"></a>in-bytes-keygen | 6.39 kB | 6.39 kB | 6.39 kB | mean | 5 |
| <a id="in-bytes-later-t17-n25-f16"></a>in-bytes-later | 4.1 kB | 4.08 kB | 4.12 kB | mean | 1000 |
| <a id="in-bytes-offline-t17-n25-f16"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="in-bytes-online-t17-n25-f16"></a>in-bytes-online | 4.1 kB | 4.08 kB | 4.12 kB | mean | 1000 |
| <a id="rounds-keygen-t17-n25-f16"></a>rounds-keygen | 3 | 3 | 3 | mean | 5 |
| <a id="rounds-offline-t17-n25-f16"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t17-n25-f16"></a>rounds-online | 2.02 | 2 | 2.03 | mean | 1000 |
| <a id="rounds-online-p90-t17-n25-f16"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 1000 |
| <a id="store-t17-n25-f16"></a>store | 60.7 kB | 60.7 kB | 60.7 kB | mean | 5 |
| <a id="verify-bytes-t17-n25-f16"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16"></a>verify-bytes-first | 61.5 kB | 61.5 kB | 61.5 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="verify-time-first-t17-n25-f16"></a>verify-time-first | 1.92 ms | 1.92 ms | 1.92 ms | median | 124 |
| <a id="wall-t17-n25-f16"></a>wall | 2.2 ms | 2.19 ms | 2.21 ms | median | 1000 |
| <a id="wall-first-t17-n25-f16"></a>wall-first | 2.18 ms | 2.18 ms | 2.24 ms | median | 5 |
| <a id="wall-keygen-t17-n25-f16"></a>wall-keygen | 4.17 ms | 4.17 ms | 4.22 ms | median | 5 |
| <a id="wall-offline-t17-n25-f16"></a>wall-offline | 1.3 ms | 1.3 ms | 1.3 ms | median | 1000 |
| <a id="wall-online-t17-n25-f16"></a>wall-online | 894 µs | 890 µs | 902 µs | median | 1000 |
| <a id="wall-online-p90-t17-n25-f16"></a>wall-online-p90 | 854 µs | 834 µs | 12.6 ms | p90 | 1000 |

<a id="t67-n100-f66-case-new-key-offers-made-ahead"></a>

## t = 67, n = 100, f = 66, case = new key, offers made ahead

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-case-new-key-offers-made-ahead"></a>accept | 1 | 1 | 1 | mean | 5 |
| <a id="bytes-first-t67-n100-f66-case-new-key-offers-made-ahead"></a>bytes-first | 13 kB | 13 kB | 13 kB | mean | 5 |
| <a id="bytes-later-t67-n100-f66-case-new-key-offers-made-ahead"></a>bytes-later | 13 kB | 13 kB | 13 kB | mean | 5 |
| <a id="bytes-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>bytes-offline | 4.48 kB | 4.48 kB | 4.48 kB | mean | 5 |
| <a id="bytes-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>bytes-online | 8.49 kB | 8.49 kB | 8.49 kB | mean | 5 |
| <a id="coordinator-bytes-later-t67-n100-f66-case-new-key-offers-made-ahead"></a>coordinator-bytes-later | 1.47 MB | 1.47 MB | 1.47 MB | mean | 5 |
| <a id="coordinator-bytes-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="coordinator-bytes-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>coordinator-bytes-online | 1.47 MB | 1.47 MB | 1.47 MB | mean | 5 |
| <a id="cpu-coordinator-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-coordinator | 10.6 ms | 10.6 ms | 10.8 ms | median | 5 |
| <a id="cpu-coordinator-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 5 |
| <a id="cpu-coordinator-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-coordinator-online | 10.6 ms | 10.6 ms | 10.8 ms | median | 5 |
| <a id="cpu-party-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party | 4.59 ms | 4.55 ms | 4.62 ms | median | 5 |
| <a id="cpu-party-mean-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party-mean | 3.74 ms | 3.72 ms | 3.75 ms | median | 5 |
| <a id="cpu-party-mean-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party-mean-offline | 597 µs | 597 µs | 597 µs | median | 5 |
| <a id="cpu-party-mean-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party-mean-online | 3.14 ms | 3.12 ms | 3.15 ms | median | 5 |
| <a id="cpu-party-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party-offline | 672 µs | 666 µs | 677 µs | median | 5 |
| <a id="cpu-party-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>cpu-party-online | 3.98 ms | 3.94 ms | 4.01 ms | median | 5 |
| <a id="in-bytes-later-t67-n100-f66-case-new-key-offers-made-ahead"></a>in-bytes-later | 21.9 kB | 21.9 kB | 21.9 kB | mean | 5 |
| <a id="in-bytes-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 5 |
| <a id="in-bytes-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>in-bytes-online | 21.9 kB | 21.9 kB | 21.9 kB | mean | 5 |
| <a id="rounds-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>rounds-offline | 1 | 1 | 1 | mean | 5 |
| <a id="rounds-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>rounds-online | 3 | 3 | 3 | mean | 5 |
| <a id="wall-t67-n100-f66-case-new-key-offers-made-ahead"></a>wall | 15.5 ms | 15.4 ms | 15.8 ms | median | 5 |
| <a id="wall-first-t67-n100-f66-case-new-key-offers-made-ahead"></a>wall-first | 15.5 ms | 15.4 ms | 15.8 ms | median | 5 |
| <a id="wall-offline-t67-n100-f66-case-new-key-offers-made-ahead"></a>wall-offline | 672 µs | 666 µs | 677 µs | median | 5 |
| <a id="wall-online-t67-n100-f66-case-new-key-offers-made-ahead"></a>wall-online | 14.8 ms | 14.7 ms | 15.1 ms | median | 5 |

<a id="t67-n100-f66-case-whole-life-of-a-key"></a>

## t = 67, n = 100, f = 66, case = whole life of a key

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-case-whole-life-of-a-key"></a>accept | 0.991 | 0.986 | 0.998 | mean | 1459 |
| <a id="bytes-later-t67-n100-f66-case-whole-life-of-a-key"></a>bytes-later | 5.19 kB | 5.15 kB | 5.22 kB | mean | 1446 |
| <a id="bytes-with-keygen-t67-n100-f66-case-whole-life-of-a-key"></a>bytes-with-keygen | 5.2 kB | 5.17 kB | 5.23 kB | mean | 1446 |
| <a id="rounds-online-t67-n100-f66-case-whole-life-of-a-key"></a>rounds-online | 2.03 | 2.01 | 2.04 | mean | 1446 |
| <a id="signatures-per-key-t67-n100-f66-case-whole-life-of-a-key"></a>signatures-per-key | 482 | 470 | 492 | mean | 3 |

<a id="t67-n100-f66"></a>

## t = 67, n = 100, f = 66

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66"></a>accept | 0.989 | 0.976 | 1 | mean | 1011 |
| <a id="bytes-first-t67-n100-f66"></a>bytes-first | 5.14 kB | 5.14 kB | 5.14 kB | mean | 5 |
| <a id="bytes-keygen-t67-n100-f66"></a>bytes-keygen | 7.84 kB | 7.84 kB | 7.84 kB | mean | 5 |
| <a id="bytes-later-t67-n100-f66"></a>bytes-later | 5.19 kB | 5.14 kB | 5.26 kB | mean | 1000 |
| <a id="bytes-offline-t67-n100-f66"></a>bytes-offline | 2.37 kB | 2.37 kB | 2.37 kB | mean | 1000 |
| <a id="bytes-online-t67-n100-f66"></a>bytes-online | 2.82 kB | 2.77 kB | 2.9 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t67-n100-f66"></a>coordinator-bytes-keygen | 806 kB | 806 kB | 806 kB | mean | 5 |
| <a id="coordinator-bytes-later-t67-n100-f66"></a>coordinator-bytes-later | 669 kB | 661 kB | 678 kB | mean | 1000 |
| <a id="coordinator-bytes-offline-t67-n100-f66"></a>coordinator-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="coordinator-bytes-online-t67-n100-f66"></a>coordinator-bytes-online | 669 kB | 661 kB | 678 kB | mean | 1000 |
| <a id="cpu-coordinator-t67-n100-f66"></a>cpu-coordinator | 2.01 ms | 1.78 ms | 2.36 ms | median | 1000 |
| <a id="cpu-coordinator-keygen-t67-n100-f66"></a>cpu-coordinator-keygen | 9.12 ms | 9.01 ms | 9.19 ms | median | 5 |
| <a id="cpu-coordinator-offline-t67-n100-f66"></a>cpu-coordinator-offline | 0 ms | 0 ms | 0 ms | median | 1000 |
| <a id="cpu-coordinator-online-t67-n100-f66"></a>cpu-coordinator-online | 2.01 ms | 1.78 ms | 2.36 ms | median | 1000 |
| <a id="cpu-party-t67-n100-f66"></a>cpu-party | 2.01 ms | 2.01 ms | 2.04 ms | median | 1000 |
| <a id="cpu-party-keygen-t67-n100-f66"></a>cpu-party-keygen | 2.67 ms | 2.65 ms | 2.71 ms | median | 5 |
| <a id="cpu-party-mean-t67-n100-f66"></a>cpu-party-mean | 1.91 ms | 1.91 ms | 1.94 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t67-n100-f66"></a>cpu-party-mean-keygen | 1.84 ms | 1.82 ms | 1.85 ms | median | 5 |
| <a id="cpu-party-mean-offline-t67-n100-f66"></a>cpu-party-mean-offline | 1.15 ms | 1.15 ms | 1.15 ms | median | 1000 |
| <a id="cpu-party-mean-online-t67-n100-f66"></a>cpu-party-mean-online | 762 µs | 762 µs | 790 µs | median | 1000 |
| <a id="cpu-party-offline-t67-n100-f66"></a>cpu-party-offline | 1.17 ms | 1.17 ms | 1.18 ms | median | 1000 |
| <a id="cpu-party-online-t67-n100-f66"></a>cpu-party-online | 835 µs | 834 µs | 865 µs | median | 1000 |
| <a id="in-bytes-keygen-t67-n100-f66"></a>in-bytes-keygen | 12 kB | 12 kB | 12 kB | mean | 5 |
| <a id="in-bytes-later-t67-n100-f66"></a>in-bytes-later | 9.98 kB | 9.87 kB | 10.1 kB | mean | 1000 |
| <a id="in-bytes-offline-t67-n100-f66"></a>in-bytes-offline | 0 B | 0 B | 0 B | mean | 1000 |
| <a id="in-bytes-online-t67-n100-f66"></a>in-bytes-online | 9.98 kB | 9.87 kB | 10.1 kB | mean | 1000 |
| <a id="rounds-keygen-t67-n100-f66"></a>rounds-keygen | 3 | 3 | 3 | mean | 5 |
| <a id="rounds-offline-t67-n100-f66"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t67-n100-f66"></a>rounds-online | 2.03 | 2 | 2.08 | mean | 1000 |
| <a id="rounds-online-p90-t67-n100-f66"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 1000 |
| <a id="store-t67-n100-f66"></a>store | 207 kB | 207 kB | 207 kB | mean | 5 |
| <a id="verify-bytes-t67-n100-f66"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66"></a>verify-bytes-first | 227 kB | 227 kB | 227 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="verify-time-first-t67-n100-f66"></a>verify-time-first | 7.29 ms | 7.29 ms | 7.3 ms | median | 31 |
| <a id="wall-t67-n100-f66"></a>wall | 4.05 ms | 3.82 ms | 4.43 ms | median | 1000 |
| <a id="wall-first-t67-n100-f66"></a>wall-first | 3.63 ms | 3.62 ms | 3.74 ms | median | 5 |
| <a id="wall-keygen-t67-n100-f66"></a>wall-keygen | 11.8 ms | 11.8 ms | 12.2 ms | median | 5 |
| <a id="wall-offline-t67-n100-f66"></a>wall-offline | 1.2 ms | 1.2 ms | 1.2 ms | median | 1000 |
| <a id="wall-online-t67-n100-f66"></a>wall-online | 2.85 ms | 2.62 ms | 3.23 ms | median | 1000 |
| <a id="wall-online-p90-t67-n100-f66"></a>wall-online-p90 | 2.85 ms | 2.43 ms | 43.5 ms | p90 | 1000 |
