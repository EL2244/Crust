# Measured costs: Graupel

Signing runs on dealt keys, and key generation is measured separately. Each party also stores a public table and works on eight threads. See the [page](../../ideas/test-hidden/graupel.md), [specification](../../specs/graupel.md), [graupel](../../code/graupel/core), [graupel-keygen](../../code/graupel/keygen), [graupel-reshare](../../code/graupel/reshare).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *block*: attempts in one homomorphic evaluation.

Costs of this design: *store-pool*: a ready batch of one block, in a signer's memory.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh graupel 2-of-3 3-of-5` | measured, 8 | `0b45162de0a8` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh graupel-keygen 2-of-3 3-of-5 7-of-10` | measured, 8 | `7d620a462ef8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh graupel-reshare` | measured, 4 | `61d3709e85bb` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh graupel 7-of-10` | measured, 8 | `0b45162de0a8` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh graupel 17-of-25` | measured, 8 | `0b45162de0a8` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh graupel-keygen 17-of-25` | measured, 8 | `7d620a462ef8` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh graupel 67-of-100` | measured, 8 | `0b45162de0a8` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh graupel-keygen 67-of-100` | measured, 8 | `7d620a462ef8` |

<a id="t2-n3-f1-block7-threads8"></a>

## t = 2, n = 3, f = 1, block = 7, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-block7-threads8"></a>accept | 0.486 | 0.482 | 0.49 | mean | 105 |
| <a id="bytes-first-t2-n3-f1-block7-threads8"></a>bytes-first | 29.9 kB | 24.7 kB | 35.1 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-block7-threads8"></a>bytes-later | 16.5 kB | 16.3 kB | 16.6 kB | mean | 51 |
| <a id="bytes-offline-t2-n3-f1-block7-threads8"></a>bytes-offline | 5.72 kB | 5.67 kB | 5.76 kB | mean | 51 |
| <a id="bytes-online-t2-n3-f1-block7-threads8"></a>bytes-online | 10.8 kB | 10.7 kB | 10.8 kB | mean | 51 |
| <a id="coordinator-bytes-later-t2-n3-f1-block7-threads8"></a>coordinator-bytes-later | 12.4 kB | 12.3 kB | 12.5 kB | mean | 51 |
| <a id="coordinator-bytes-offline-t2-n3-f1-block7-threads8"></a>coordinator-bytes-offline | 11.8 kB | 11.7 kB | 11.9 kB | mean | 51 |
| <a id="coordinator-bytes-online-t2-n3-f1-block7-threads8"></a>coordinator-bytes-online | 684 B | 678 B | 689 B | mean | 51 |
| <a id="cpu-coordinator-t2-n3-f1-block7-threads8"></a>cpu-coordinator | 5.67 ms | 5.64 ms | 5.69 ms | median | 51 |
| <a id="cpu-coordinator-offline-t2-n3-f1-block7-threads8"></a>cpu-coordinator-offline | 70.4 µs | 69.6 µs | 71.3 µs | median | 51 |
| <a id="cpu-coordinator-online-t2-n3-f1-block7-threads8"></a>cpu-coordinator-online | 5.6 ms | 5.58 ms | 5.62 ms | median | 51 |
| <a id="cpu-party-t2-n3-f1-block7-threads8"></a>cpu-party | 8.42 s | 8.39 s | 8.45 s | median | 51 |
| <a id="cpu-party-mean-t2-n3-f1-block7-threads8"></a>cpu-party-mean | 8.39 s | 8.36 s | 8.43 s | median | 51 |
| <a id="cpu-party-mean-offline-t2-n3-f1-block7-threads8"></a>cpu-party-mean-offline | 8.29 s | 8.26 s | 8.33 s | median | 51 |
| <a id="cpu-party-mean-online-t2-n3-f1-block7-threads8"></a>cpu-party-mean-online | 102 ms | 102 ms | 103 ms | median | 51 |
| <a id="cpu-party-offline-t2-n3-f1-block7-threads8"></a>cpu-party-offline | 8.31 s | 8.28 s | 8.35 s | median | 51 |
| <a id="cpu-party-online-t2-n3-f1-block7-threads8"></a>cpu-party-online | 107 ms | 106 ms | 107 ms | median | 51 |
| <a id="in-bytes-later-t2-n3-f1-block7-threads8"></a>in-bytes-later | 6.22 kB | 6.17 kB | 6.27 kB | mean | 51 |
| <a id="in-bytes-offline-t2-n3-f1-block7-threads8"></a>in-bytes-offline | 5.88 kB | 5.83 kB | 5.93 kB | mean | 51 |
| <a id="in-bytes-online-t2-n3-f1-block7-threads8"></a>in-bytes-online | 342 B | 339 B | 344 B | mean | 51 |
| <a id="rounds-offline-t2-n3-f1-block7-threads8"></a>rounds-offline | 3 | 3 | 3 | mean | 15 |
| <a id="rounds-online-t2-n3-f1-block7-threads8"></a>rounds-online | 6.18 | 6.12 | 6.22 | mean | 51 |
| <a id="rounds-online-p90-t2-n3-f1-block7-threads8"></a>rounds-online-p90 | 12 | 6 | 18 | p90 | 51 |
| <a id="store-t2-n3-f1-block7-threads8"></a>store | 325 kB | 325 kB | 325 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-block7-threads8"></a>store-pool | 95.7 MB | 95.7 MB | 95.7 MB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-block7-threads8"></a>table-bytes | 269 MB | 269 MB | 269 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-block7-threads8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-block7-threads8"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t2-n3-f1-block7-threads8"></a>wall | 1.39 s | 1.38 s | 1.4 s | median | 51 |
| <a id="wall-first-t2-n3-f1-block7-threads8"></a>wall-first | 4.6 s | 4.59 s | 4.61 s | median | 2 |
| <a id="wall-offline-t2-n3-f1-block7-threads8"></a>wall-offline | 1.28 s | 1.27 s | 1.28 s | median | 51 |
| <a id="wall-online-t2-n3-f1-block7-threads8"></a>wall-online | 113 ms | 112 ms | 113 ms | median | 51 |
| <a id="wall-online-p90-t2-n3-f1-block7-threads8"></a>wall-online-p90 | 218 ms | 107 ms | 327 ms | p90 | 51 |

<a id="t2-n3-f1-threads8"></a>

## t = 2, n = 3, f = 1, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t2-n3-f1-threads8"></a>bytes-keygen | 311 MB | 311 MB | 311 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-threads8"></a>coordinator-bytes-keygen | 918 MB | 918 MB | 918 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-threads8"></a>cpu-coordinator-keygen | 4.48 s | 4.48 s | 4.48 s | median | 1 |
| <a id="cpu-party-keygen-t2-n3-f1-threads8"></a>cpu-party-keygen | 82.3 s | 82.3 s | 82.3 s | median | 1 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-threads8"></a>cpu-party-mean-keygen | 80 s | 80 s | 80 s | median | 1 |
| <a id="in-bytes-keygen-t2-n3-f1-threads8"></a>in-bytes-keygen | 306 MB | 306 MB | 306 MB | mean | 1 |
| <a id="rounds-keygen-t2-n3-f1-threads8"></a>rounds-keygen | 33 | 33 | 33 | mean | 1 |
| <a id="wall-keygen-t2-n3-f1-threads8"></a>wall-keygen | 32.2 s | 32.2 s | 32.2 s | median | 1 |

<a id="t2-n3-f1"></a>

## t = 2, n = 3, f = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-reshare-t2-n3-f1"></a>bytes-reshare | 652 kB | 652 kB | 652 kB | mean | 3 |
| <a id="coordinator-bytes-reshare-t2-n3-f1"></a>coordinator-bytes-reshare | 1.33 MB | 1.33 MB | 1.33 MB | mean | 3 |
| <a id="cpu-coordinator-reshare-t2-n3-f1"></a>cpu-coordinator-reshare | 357 µs | 350 µs | 360 µs | median | 3 |
| <a id="cpu-party-mean-reshare-t2-n3-f1"></a>cpu-party-mean-reshare | 16.7 ms | 16.4 ms | 16.9 ms | median | 3 |
| <a id="cpu-party-reshare-t2-n3-f1"></a>cpu-party-reshare | 21.9 ms | 21.3 ms | 22 ms | median | 3 |
| <a id="in-bytes-reshare-t2-n3-f1"></a>in-bytes-reshare | 656 kB | 656 kB | 656 kB | mean | 3 |
| <a id="rounds-reshare-t2-n3-f1"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="wall-reshare-t2-n3-f1"></a>wall-reshare | 31.5 ms | 30.4 ms | 31.6 ms | median | 3 |

<a id="t3-n5-f2-block7-threads8"></a>

## t = 3, n = 5, f = 2, block = 7, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-block7-threads8"></a>accept | 0.571 | 0.49 | 0.686 | mean | 84 |
| <a id="bytes-first-t3-n5-f2-block7-threads8"></a>bytes-first | 35.5 kB | 24.8 kB | 46.1 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-block7-threads8"></a>bytes-later | 14.2 kB | 11.8 kB | 16.6 kB | mean | 48 |
| <a id="bytes-offline-t3-n5-f2-block7-threads8"></a>bytes-offline | 4.86 kB | 4.05 kB | 5.67 kB | mean | 48 |
| <a id="bytes-online-t3-n5-f2-block7-threads8"></a>bytes-online | 9.35 kB | 7.79 kB | 10.9 kB | mean | 48 |
| <a id="coordinator-bytes-later-t3-n5-f2-block7-threads8"></a>coordinator-bytes-later | 16.5 kB | 13.8 kB | 19.3 kB | mean | 48 |
| <a id="coordinator-bytes-offline-t3-n5-f2-block7-threads8"></a>coordinator-bytes-offline | 15.4 kB | 12.9 kB | 18 kB | mean | 48 |
| <a id="coordinator-bytes-online-t3-n5-f2-block7-threads8"></a>coordinator-bytes-online | 1.12 kB | 936 B | 1.31 kB | mean | 48 |
| <a id="cpu-coordinator-t3-n5-f2-block7-threads8"></a>cpu-coordinator | 4.96 ms | 4.56 ms | 5.37 ms | median | 48 |
| <a id="cpu-coordinator-offline-t3-n5-f2-block7-threads8"></a>cpu-coordinator-offline | 70.5 µs | 65.2 µs | 75.7 µs | median | 48 |
| <a id="cpu-coordinator-online-t3-n5-f2-block7-threads8"></a>cpu-coordinator-online | 4.89 ms | 4.49 ms | 5.29 ms | median | 48 |
| <a id="cpu-party-t3-n5-f2-block7-threads8"></a>cpu-party | 7.19 s | 6.59 s | 7.78 s | median | 48 |
| <a id="cpu-party-mean-t3-n5-f2-block7-threads8"></a>cpu-party-mean | 7.16 s | 6.56 s | 7.76 s | median | 48 |
| <a id="cpu-party-mean-offline-t3-n5-f2-block7-threads8"></a>cpu-party-mean-offline | 7.07 s | 6.48 s | 7.66 s | median | 48 |
| <a id="cpu-party-mean-online-t3-n5-f2-block7-threads8"></a>cpu-party-mean-online | 86.2 ms | 78.7 ms | 93.6 ms | median | 48 |
| <a id="cpu-party-offline-t3-n5-f2-block7-threads8"></a>cpu-party-offline | 7.09 s | 6.5 s | 7.68 s | median | 48 |
| <a id="cpu-party-online-t3-n5-f2-block7-threads8"></a>cpu-party-online | 92 ms | 83.9 ms | 100 ms | median | 48 |
| <a id="in-bytes-later-t3-n5-f2-block7-threads8"></a>in-bytes-later | 5.52 kB | 4.6 kB | 6.43 kB | mean | 48 |
| <a id="in-bytes-offline-t3-n5-f2-block7-threads8"></a>in-bytes-offline | 5.14 kB | 4.28 kB | 6 kB | mean | 48 |
| <a id="in-bytes-online-t3-n5-f2-block7-threads8"></a>in-bytes-online | 374 B | 312 B | 437 B | mean | 48 |
| <a id="rounds-offline-t3-n5-f2-block7-threads8"></a>rounds-offline | 3 | 3 | 3 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-block7-threads8"></a>rounds-online | 5.25 | 4.38 | 6.12 | mean | 48 |
| <a id="store-t3-n5-f2-block7-threads8"></a>store | 325 kB | 325 kB | 325 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-block7-threads8"></a>store-pool | 95.7 MB | 95.7 MB | 95.7 MB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-block7-threads8"></a>table-bytes | 269 MB | 269 MB | 269 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-block7-threads8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-block7-threads8"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n5-f2-block7-threads8"></a>wall | 1.19 s | 1.09 s | 1.29 s | median | 48 |
| <a id="wall-first-t3-n5-f2-block7-threads8"></a>wall-first | 4.65 s | 4.59 s | 4.71 s | median | 2 |
| <a id="wall-offline-t3-n5-f2-block7-threads8"></a>wall-offline | 1.09 s | 1 s | 1.19 s | median | 48 |
| <a id="wall-online-t3-n5-f2-block7-threads8"></a>wall-online | 97 ms | 88.5 ms | 106 ms | median | 48 |

<a id="t3-n5-f2-threads8"></a>

## t = 3, n = 5, f = 2, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t3-n5-f2-threads8"></a>bytes-keygen | 312 MB | 312 MB | 312 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-threads8"></a>coordinator-bytes-keygen | 1.53 GB | 1.53 GB | 1.53 GB | mean | 1 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-threads8"></a>cpu-coordinator-keygen | 6.08 s | 6.08 s | 6.08 s | median | 1 |
| <a id="cpu-party-keygen-t3-n5-f2-threads8"></a>cpu-party-keygen | 82.1 s | 82.1 s | 82.1 s | median | 1 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-threads8"></a>cpu-party-mean-keygen | 79.8 s | 79.8 s | 79.8 s | median | 1 |
| <a id="in-bytes-keygen-t3-n5-f2-threads8"></a>in-bytes-keygen | 306 MB | 306 MB | 306 MB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f2-threads8"></a>rounds-keygen | 33 | 33 | 33 | mean | 1 |
| <a id="wall-keygen-t3-n5-f2-threads8"></a>wall-keygen | 33.8 s | 33.8 s | 33.8 s | median | 1 |

<a id="t3-n5-f2"></a>

## t = 3, n = 5, f = 2

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-reshare-t3-n5-f2"></a>bytes-reshare | 978 kB | 978 kB | 978 kB | mean | 3 |
| <a id="coordinator-bytes-reshare-t3-n5-f2"></a>coordinator-bytes-reshare | 3.02 MB | 3.02 MB | 3.02 MB | mean | 3 |
| <a id="cpu-coordinator-reshare-t3-n5-f2"></a>cpu-coordinator-reshare | 708 µs | 696 µs | 768 µs | median | 3 |
| <a id="cpu-party-mean-reshare-t3-n5-f2"></a>cpu-party-mean-reshare | 20.8 ms | 20.7 ms | 21.1 ms | median | 3 |
| <a id="cpu-party-reshare-t3-n5-f2"></a>cpu-party-reshare | 24.5 ms | 24.4 ms | 25 ms | median | 3 |
| <a id="in-bytes-reshare-t3-n5-f2"></a>in-bytes-reshare | 987 kB | 987 kB | 987 kB | mean | 3 |
| <a id="rounds-reshare-t3-n5-f2"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="wall-reshare-t3-n5-f2"></a>wall-reshare | 38.6 ms | 38.5 ms | 39.6 ms | median | 3 |

<a id="t7-n10-f6-block7-threads8"></a>

## t = 7, n = 10, f = 6, block = 7, threads = 8

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-block7-threads8"></a>accept | 0.549 | 0.49 | 0.619 | mean | 91 |
| <a id="bytes-first-t7-n10-f6-block7-threads8"></a>bytes-first | 25.3 kB | 25.3 kB | 25.3 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f6-block7-threads8"></a>bytes-later | 15.7 kB | 13.9 kB | 17.6 kB | mean | 50 |
| <a id="bytes-offline-t7-n10-f6-block7-threads8"></a>bytes-offline | 5.05 kB | 4.49 kB | 5.67 kB | mean | 50 |
| <a id="bytes-online-t7-n10-f6-block7-threads8"></a>bytes-online | 10.6 kB | 9.4 kB | 11.9 kB | mean | 50 |
| <a id="coordinator-bytes-later-t7-n10-f6-block7-threads8"></a>coordinator-bytes-later | 46.7 kB | 41.4 kB | 52.4 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t7-n10-f6-block7-threads8"></a>coordinator-bytes-offline | 41.5 kB | 36.8 kB | 46.6 kB | mean | 50 |
| <a id="coordinator-bytes-online-t7-n10-f6-block7-threads8"></a>coordinator-bytes-online | 5.17 kB | 4.59 kB | 5.8 kB | mean | 50 |
| <a id="cpu-coordinator-t7-n10-f6-block7-threads8"></a>cpu-coordinator | 5.67 ms | 5.35 ms | 6 ms | median | 50 |
| <a id="cpu-coordinator-offline-t7-n10-f6-block7-threads8"></a>cpu-coordinator-offline | 114 µs | 109 µs | 118 µs | median | 50 |
| <a id="cpu-coordinator-online-t7-n10-f6-block7-threads8"></a>cpu-coordinator-online | 5.56 ms | 5.24 ms | 5.89 ms | median | 50 |
| <a id="cpu-party-t7-n10-f6-block7-threads8"></a>cpu-party | 7.5 s | 7.07 s | 7.93 s | median | 50 |
| <a id="cpu-party-mean-t7-n10-f6-block7-threads8"></a>cpu-party-mean | 7.45 s | 7.02 s | 7.89 s | median | 50 |
| <a id="cpu-party-mean-offline-t7-n10-f6-block7-threads8"></a>cpu-party-mean-offline | 7.36 s | 6.93 s | 7.79 s | median | 50 |
| <a id="cpu-party-mean-online-t7-n10-f6-block7-threads8"></a>cpu-party-mean-online | 90 ms | 84.8 ms | 95.2 ms | median | 50 |
| <a id="cpu-party-offline-t7-n10-f6-block7-threads8"></a>cpu-party-offline | 7.4 s | 6.97 s | 7.83 s | median | 50 |
| <a id="cpu-party-online-t7-n10-f6-block7-threads8"></a>cpu-party-online | 101 ms | 95.1 ms | 107 ms | median | 50 |
| <a id="in-bytes-later-t7-n10-f6-block7-threads8"></a>in-bytes-later | 6.67 kB | 5.92 kB | 7.48 kB | mean | 50 |
| <a id="in-bytes-offline-t7-n10-f6-block7-threads8"></a>in-bytes-offline | 5.93 kB | 5.26 kB | 6.65 kB | mean | 50 |
| <a id="in-bytes-online-t7-n10-f6-block7-threads8"></a>in-bytes-online | 739 B | 656 B | 829 B | mean | 50 |
| <a id="rounds-offline-t7-n10-f6-block7-threads8"></a>rounds-offline | 3 | 3 | 3 | mean | 13 |
| <a id="rounds-online-t7-n10-f6-block7-threads8"></a>rounds-online | 5.46 | 4.85 | 6.12 | mean | 50 |
| <a id="rounds-online-p90-t7-n10-f6-block7-threads8"></a>rounds-online-p90 | 12 | 3 | 18 | p90 | 50 |
| <a id="store-t7-n10-f6-block7-threads8"></a>store | 325 kB | 325 kB | 325 kB | mean | 2 |
| <a id="store-pool-t7-n10-f6-block7-threads8"></a>store-pool | 95.7 MB | 95.7 MB | 95.7 MB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-block7-threads8"></a>table-bytes | 269 MB | 269 MB | 269 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-block7-threads8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-block7-threads8"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t7-n10-f6-block7-threads8"></a>wall | 1.25 s | 1.17 s | 1.32 s | median | 50 |
| <a id="wall-first-t7-n10-f6-block7-threads8"></a>wall-first | 4.54 s | 4.53 s | 4.55 s | median | 2 |
| <a id="wall-offline-t7-n10-f6-block7-threads8"></a>wall-offline | 1.14 s | 1.07 s | 1.21 s | median | 50 |
| <a id="wall-online-t7-n10-f6-block7-threads8"></a>wall-online | 107 ms | 100 ms | 113 ms | median | 50 |
| <a id="wall-online-p90-t7-n10-f6-block7-threads8"></a>wall-online-p90 | 237 ms | 60.6 ms | 348 ms | p90 | 50 |

<a id="t7-n10-f6-threads8"></a>

## t = 7, n = 10, f = 6, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-threads8"></a>bytes-keygen | 313 MB | 313 MB | 313 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-threads8"></a>coordinator-bytes-keygen | 3.05 GB | 3.05 GB | 3.05 GB | mean | 1 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-threads8"></a>cpu-coordinator-keygen | 11.8 s | 11.8 s | 11.8 s | median | 1 |
| <a id="cpu-party-keygen-t7-n10-f6-threads8"></a>cpu-party-keygen | 82.3 s | 82.3 s | 82.3 s | median | 1 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-threads8"></a>cpu-party-mean-keygen | 80.4 s | 80.4 s | 80.4 s | median | 1 |
| <a id="in-bytes-keygen-t7-n10-f6-threads8"></a>in-bytes-keygen | 306 MB | 306 MB | 306 MB | mean | 1 |
| <a id="rounds-keygen-t7-n10-f6-threads8"></a>rounds-keygen | 33 | 33 | 33 | mean | 1 |
| <a id="wall-keygen-t7-n10-f6-threads8"></a>wall-keygen | 39.9 s | 39.9 s | 39.9 s | median | 1 |

<a id="t7-n10-f6"></a>

## t = 7, n = 10, f = 6

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-reshare-t7-n10-f6"></a>bytes-reshare | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="coordinator-bytes-reshare-t7-n10-f6"></a>coordinator-bytes-reshare | 9.54 MB | 9.54 MB | 9.54 MB | mean | 3 |
| <a id="cpu-coordinator-reshare-t7-n10-f6"></a>cpu-coordinator-reshare | 4.14 ms | 4.01 ms | 4.22 ms | median | 3 |
| <a id="cpu-party-mean-reshare-t7-n10-f6"></a>cpu-party-mean-reshare | 34 ms | 34 ms | 34.1 ms | median | 3 |
| <a id="cpu-party-reshare-t7-n10-f6"></a>cpu-party-reshare | 37.9 ms | 37.8 ms | 38.8 ms | median | 3 |
| <a id="in-bytes-reshare-t7-n10-f6"></a>in-bytes-reshare | 2.3 MB | 2.3 MB | 2.3 MB | mean | 3 |
| <a id="rounds-reshare-t7-n10-f6"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="wall-reshare-t7-n10-f6"></a>wall-reshare | 68.9 ms | 68.7 ms | 69.6 ms | median | 3 |

<a id="t17-n25-f16-block7-threads8"></a>

## t = 17, n = 25, f = 16, block = 7, threads = 8

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-block7-threads8"></a>accept | 0.429 | 0.357 | 0.524 | mean | 49 |
| <a id="bytes-first-t17-n25-f16-block7-threads8"></a>bytes-first | 30.7 kB | 27 kB | 34.5 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-block7-threads8"></a>bytes-later | 24.1 kB | 19.7 kB | 28.9 kB | mean | 21 |
| <a id="bytes-offline-t17-n25-f16-block7-threads8"></a>bytes-offline | 6.48 kB | 5.3 kB | 7.78 kB | mean | 21 |
| <a id="bytes-online-t17-n25-f16-block7-threads8"></a>bytes-online | 17.6 kB | 14.4 kB | 21.1 kB | mean | 21 |
| <a id="coordinator-bytes-later-t17-n25-f16-block7-threads8"></a>coordinator-bytes-later | 196 kB | 161 kB | 235 kB | mean | 21 |
| <a id="coordinator-bytes-offline-t17-n25-f16-block7-threads8"></a>coordinator-bytes-offline | 161 kB | 132 kB | 193 kB | mean | 21 |
| <a id="coordinator-bytes-online-t17-n25-f16-block7-threads8"></a>coordinator-bytes-online | 35.1 kB | 28.8 kB | 42.2 kB | mean | 21 |
| <a id="cpu-coordinator-t17-n25-f16-block7-threads8"></a>cpu-coordinator | 8.88 ms | 8.06 ms | 9.71 ms | median | 21 |
| <a id="cpu-coordinator-offline-t17-n25-f16-block7-threads8"></a>cpu-coordinator-offline | 259 µs | 236 µs | 283 µs | median | 21 |
| <a id="cpu-coordinator-online-t17-n25-f16-block7-threads8"></a>cpu-coordinator-online | 8.62 ms | 7.82 ms | 9.43 ms | median | 21 |
| <a id="cpu-party-t17-n25-f16-block7-threads8"></a>cpu-party | 9.78 s | 8.87 s | 10.7 s | median | 21 |
| <a id="cpu-party-mean-t17-n25-f16-block7-threads8"></a>cpu-party-mean | 9.67 s | 8.75 s | 10.6 s | median | 21 |
| <a id="cpu-party-mean-offline-t17-n25-f16-block7-threads8"></a>cpu-party-mean-offline | 9.54 s | 8.64 s | 10.4 s | median | 21 |
| <a id="cpu-party-mean-online-t17-n25-f16-block7-threads8"></a>cpu-party-mean-online | 123 ms | 111 ms | 135 ms | median | 21 |
| <a id="cpu-party-offline-t17-n25-f16-block7-threads8"></a>cpu-party-offline | 9.63 s | 8.74 s | 10.5 s | median | 21 |
| <a id="cpu-party-online-t17-n25-f16-block7-threads8"></a>cpu-party-online | 143 ms | 130 ms | 157 ms | median | 21 |
| <a id="in-bytes-later-t17-n25-f16-block7-threads8"></a>in-bytes-later | 11.5 kB | 9.44 kB | 13.8 kB | mean | 21 |
| <a id="in-bytes-offline-t17-n25-f16-block7-threads8"></a>in-bytes-offline | 9.47 kB | 7.75 kB | 11.4 kB | mean | 21 |
| <a id="in-bytes-online-t17-n25-f16-block7-threads8"></a>in-bytes-online | 2.07 kB | 1.69 kB | 2.48 kB | mean | 21 |
| <a id="rounds-offline-t17-n25-f16-block7-threads8"></a>rounds-offline | 3 | 3 | 3 | mean | 7 |
| <a id="rounds-online-t17-n25-f16-block7-threads8"></a>rounds-online | 7 | 5.73 | 8.4 | mean | 21 |
| <a id="store-t17-n25-f16-block7-threads8"></a>store | 326 kB | 326 kB | 326 kB | mean | 2 |
| <a id="store-pool-t17-n25-f16-block7-threads8"></a>store-pool | 95.7 MB | 95.7 MB | 95.7 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-block7-threads8"></a>table-bytes | 269 MB | 269 MB | 269 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-block7-threads8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-block7-threads8"></a>verify-time | 99.9 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f16-block7-threads8"></a>wall | 1.69 s | 1.55 s | 1.83 s | median | 21 |
| <a id="wall-first-t17-n25-f16-block7-threads8"></a>wall-first | 4.96 s | 4.76 s | 5.16 s | median | 2 |
| <a id="wall-offline-t17-n25-f16-block7-threads8"></a>wall-offline | 1.53 s | 1.41 s | 1.66 s | median | 21 |
| <a id="wall-online-t17-n25-f16-block7-threads8"></a>wall-online | 153 ms | 138 ms | 168 ms | median | 21 |

<a id="t17-n25-f16-threads8"></a>

## t = 17, n = 25, f = 16, threads = 8

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-threads8"></a>bytes-keygen | 314 MB | 314 MB | 314 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-threads8"></a>coordinator-bytes-keygen | 7.7 GB | 7.7 GB | 7.7 GB | mean | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-threads8"></a>cpu-coordinator-keygen | 27 s | 27 s | 27 s | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-threads8"></a>cpu-party-keygen | 83.1 s | 83.1 s | 83.1 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-threads8"></a>cpu-party-mean-keygen | 80.9 s | 80.9 s | 80.9 s | median | 1 |
| <a id="in-bytes-keygen-t17-n25-f16-threads8"></a>in-bytes-keygen | 309 MB | 309 MB | 309 MB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-threads8"></a>rounds-keygen | 33 | 33 | 33 | mean | 1 |
| <a id="wall-keygen-t17-n25-f16-threads8"></a>wall-keygen | 55.6 s | 55.6 s | 55.6 s | median | 1 |

<a id="t17-n25-f16"></a>

## t = 17, n = 25, f = 16

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-reshare-t17-n25-f16"></a>bytes-reshare | 2.95 MB | 2.95 MB | 2.95 MB | mean | 3 |
| <a id="coordinator-bytes-reshare-t17-n25-f16"></a>coordinator-bytes-reshare | 52.5 MB | 52.5 MB | 52.5 MB | mean | 3 |
| <a id="cpu-coordinator-reshare-t17-n25-f16"></a>cpu-coordinator-reshare | 33.6 ms | 33.3 ms | 33.8 ms | median | 3 |
| <a id="cpu-party-mean-reshare-t17-n25-f16"></a>cpu-party-mean-reshare | 73.8 ms | 73.6 ms | 73.9 ms | median | 3 |
| <a id="cpu-party-reshare-t17-n25-f16"></a>cpu-party-reshare | 76.7 ms | 76.6 ms | 77.2 ms | median | 3 |
| <a id="in-bytes-reshare-t17-n25-f16"></a>in-bytes-reshare | 5.59 MB | 5.59 MB | 5.59 MB | mean | 3 |
| <a id="rounds-reshare-t17-n25-f16"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="wall-reshare-t17-n25-f16"></a>wall-reshare | 179 ms | 178 ms | 180 ms | median | 3 |

<a id="t67-n100-f66-block7-threads8"></a>

## t = 67, n = 100, f = 66, block = 7, threads = 8

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-block7-threads8"></a>accept | 0.381 | 0.381 | 0.381 | mean | 42 |
| <a id="bytes-first-t67-n100-f66-block7-threads8"></a>bytes-first | 38.4 kB | 38.4 kB | 38.4 kB | mean | 2 |
| <a id="bytes-later-t67-n100-f66-block7-threads8"></a>bytes-later | 57 kB | 57 kB | 57 kB | mean | 16 |
| <a id="bytes-offline-t67-n100-f66-block7-threads8"></a>bytes-offline | 7.29 kB | 7.29 kB | 7.29 kB | mean | 16 |
| <a id="bytes-online-t67-n100-f66-block7-threads8"></a>bytes-online | 49.7 kB | 49.7 kB | 49.7 kB | mean | 16 |
| <a id="coordinator-bytes-later-t67-n100-f66-block7-threads8"></a>coordinator-bytes-later | 2 MB | 2 MB | 2 MB | mean | 16 |
| <a id="coordinator-bytes-offline-t67-n100-f66-block7-threads8"></a>coordinator-bytes-offline | 1.42 MB | 1.42 MB | 1.42 MB | mean | 16 |
| <a id="coordinator-bytes-online-t67-n100-f66-block7-threads8"></a>coordinator-bytes-online | 578 kB | 578 kB | 578 kB | mean | 16 |
| <a id="cpu-coordinator-t67-n100-f66-block7-threads8"></a>cpu-coordinator | 22 ms | 22 ms | 22 ms | median | 16 |
| <a id="cpu-coordinator-offline-t67-n100-f66-block7-threads8"></a>cpu-coordinator-offline | 982 µs | 980 µs | 985 µs | median | 16 |
| <a id="cpu-coordinator-online-t67-n100-f66-block7-threads8"></a>cpu-coordinator-online | 21 ms | 21 ms | 21 ms | median | 16 |
| <a id="cpu-party-t67-n100-f66-block7-threads8"></a>cpu-party | 11.3 s | 11.2 s | 11.3 s | median | 16 |
| <a id="cpu-party-mean-t67-n100-f66-block7-threads8"></a>cpu-party-mean | 10.9 s | 10.9 s | 10.9 s | median | 16 |
| <a id="cpu-party-mean-offline-t67-n100-f66-block7-threads8"></a>cpu-party-mean-offline | 10.7 s | 10.7 s | 10.7 s | median | 16 |
| <a id="cpu-party-mean-online-t67-n100-f66-block7-threads8"></a>cpu-party-mean-online | 212 ms | 211 ms | 212 ms | median | 16 |
| <a id="cpu-party-offline-t67-n100-f66-block7-threads8"></a>cpu-party-offline | 11 s | 11 s | 11 s | median | 16 |
| <a id="cpu-party-online-t67-n100-f66-block7-threads8"></a>cpu-party-online | 235 ms | 235 ms | 236 ms | median | 16 |
| <a id="in-bytes-later-t67-n100-f66-block7-threads8"></a>in-bytes-later | 29.8 kB | 29.8 kB | 29.8 kB | mean | 16 |
| <a id="in-bytes-offline-t67-n100-f66-block7-threads8"></a>in-bytes-offline | 21.2 kB | 21.2 kB | 21.2 kB | mean | 16 |
| <a id="in-bytes-online-t67-n100-f66-block7-threads8"></a>in-bytes-online | 8.63 kB | 8.63 kB | 8.63 kB | mean | 16 |
| <a id="rounds-offline-t67-n100-f66-block7-threads8"></a>rounds-offline | 3 | 3 | 3 | mean | 6 |
| <a id="rounds-online-t67-n100-f66-block7-threads8"></a>rounds-online | 7.88 | 7.88 | 7.88 | mean | 16 |
| <a id="store-t67-n100-f66-block7-threads8"></a>store | 328 kB | 328 kB | 328 kB | mean | 2 |
| <a id="store-pool-t67-n100-f66-block7-threads8"></a>store-pool | 95.8 MB | 95.8 MB | 95.8 MB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-block7-threads8"></a>table-bytes | 269 MB | 269 MB | 269 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-block7-threads8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-block7-threads8"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t67-n100-f66-block7-threads8"></a>wall | 2.02 s | 2.02 s | 2.03 s | median | 16 |
| <a id="wall-first-t67-n100-f66-block7-threads8"></a>wall-first | 4.86 s | 4.8 s | 4.91 s | median | 2 |
| <a id="wall-offline-t67-n100-f66-block7-threads8"></a>wall-offline | 1.76 s | 1.75 s | 1.76 s | median | 16 |
| <a id="wall-online-t67-n100-f66-block7-threads8"></a>wall-online | 262 ms | 262 ms | 263 ms | median | 16 |

<a id="t67-n100-f66-threads8"></a>

## t = 67, n = 100, f = 66, threads = 8

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t67-n100-f66-threads8"></a>bytes-keygen | 323 MB | 323 MB | 323 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-threads8"></a>coordinator-bytes-keygen | 32.2 GB | 32.2 GB | 32.2 GB | mean | 1 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-threads8"></a>cpu-coordinator-keygen | 104 s | 104 s | 104 s | median | 1 |
| <a id="cpu-party-keygen-t67-n100-f66-threads8"></a>cpu-party-keygen | 87.1 s | 87.1 s | 87.1 s | median | 1 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-threads8"></a>cpu-party-mean-keygen | 84.2 s | 84.2 s | 84.2 s | median | 1 |
| <a id="in-bytes-keygen-t67-n100-f66-threads8"></a>in-bytes-keygen | 326 MB | 326 MB | 326 MB | mean | 1 |
| <a id="rounds-keygen-t67-n100-f66-threads8"></a>rounds-keygen | 33 | 33 | 33 | mean | 1 |
| <a id="wall-keygen-t67-n100-f66-threads8"></a>wall-keygen | 137 s | 137 s | 137 s | median | 1 |

<a id="t67-n100-f66"></a>

## t = 67, n = 100, f = 66

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-reshare-t67-n100-f66"></a>bytes-reshare | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="coordinator-bytes-reshare-t67-n100-f66"></a>coordinator-bytes-reshare | 785 MB | 785 MB | 785 MB | mean | 3 |
| <a id="cpu-coordinator-reshare-t67-n100-f66"></a>cpu-coordinator-reshare | 865 ms | 855 ms | 895 ms | median | 3 |
| <a id="cpu-party-mean-reshare-t67-n100-f66"></a>cpu-party-mean-reshare | 310 ms | 309 ms | 310 ms | median | 3 |
| <a id="cpu-party-reshare-t67-n100-f66"></a>cpu-party-reshare | 435 ms | 425 ms | 435 ms | median | 3 |
| <a id="in-bytes-reshare-t67-n100-f66"></a>in-bytes-reshare | 22 MB | 22 MB | 22 MB | mean | 3 |
| <a id="rounds-reshare-t67-n100-f66"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="wall-reshare-t67-n100-f66"></a>wall-reshare | 1.55 s | 1.54 s | 1.57 s | median | 3 |
