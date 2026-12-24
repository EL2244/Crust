# Measured costs: Rime with accept bits first

Suites 2 and 4. See the [page](../../ideas/test-split/rime-shorter.md), [specification](../../specs/rime.md), [rime](../../code/rime).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Costs of this design: *store-pool*: the committed session that waits for the message, in memory; *rounds-offer*: the round of the first Offer.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh rime 2-of-2 2-of-3 5-of-7` | measured, 8 | `316bd00989a1` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh rime 3-of-5` | measured, 8 | `316bd00989a1` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh rime 4-of-5` | measured, 8 | `316bd00989a1` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh rime 5-of-5 7-of-10` | measured, 8 | `316bd00989a1` |

<a id="t2-n3-f1-set65"></a>

## t = 2, n = 3, f = 1, set = 65

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-set65"></a>accept | 0.339 | 0.334 | 0.343 | mean | 6024 |
| <a id="bytes-first-t2-n3-f1-set65"></a>bytes-first | 20.3 kB | 19.1 kB | 22.8 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-set65"></a>bytes-keygen | 28.4 kB | 28.4 kB | 28.4 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-set65"></a>bytes-later | 21.3 kB | 21.1 kB | 21.7 kB | mean | 900 |
| <a id="bytes-offline-t2-n3-f1-set65"></a>bytes-offline | 11.6 kB | 11.6 kB | 11.6 kB | mean | 900 |
| <a id="bytes-online-t2-n3-f1-set65"></a>bytes-online | 9.68 kB | 9.44 kB | 10.1 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-set65"></a>coordinator-bytes-keygen | 254 kB | 254 kB | 254 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-set65"></a>coordinator-bytes-later | 26.9 kB | 26.4 kB | 27.4 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t2-n3-f1-set65"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t2-n3-f1-set65"></a>coordinator-bytes-online | 26.7 kB | 26.2 kB | 27.2 kB | mean | 900 |
| <a id="cpu-coordinator-t2-n3-f1-set65"></a>cpu-coordinator | 1.91 ms | 1.9 ms | 1.91 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-set65"></a>cpu-coordinator-keygen | 8.59 ms | 8.5 ms | 8.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-set65"></a>cpu-coordinator-offline | 51.2 µs | 50.6 µs | 52.2 µs | median | 900 |
| <a id="cpu-coordinator-online-t2-n3-f1-set65"></a>cpu-coordinator-online | 1.85 ms | 1.84 ms | 1.86 ms | median | 900 |
| <a id="cpu-party-t2-n3-f1-set65"></a>cpu-party | 3.8 ms | 3.76 ms | 3.82 ms | median | 900 |
| <a id="cpu-party-keygen-t2-n3-f1-set65"></a>cpu-party-keygen | 17.6 ms | 17.3 ms | 17.7 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-set65"></a>cpu-party-mean | 3.79 ms | 3.75 ms | 3.81 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-set65"></a>cpu-party-mean-keygen | 16.9 ms | 16.8 ms | 17 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-set65"></a>cpu-party-mean-offline | 1.54 ms | 1.53 ms | 1.54 ms | median | 900 |
| <a id="cpu-party-mean-online-t2-n3-f1-set65"></a>cpu-party-mean-online | 2.24 ms | 2.21 ms | 2.27 ms | median | 900 |
| <a id="cpu-party-offline-t2-n3-f1-set65"></a>cpu-party-offline | 1.54 ms | 1.54 ms | 1.55 ms | median | 900 |
| <a id="cpu-party-online-t2-n3-f1-set65"></a>cpu-party-online | 2.24 ms | 2.21 ms | 2.28 ms | median | 900 |
| <a id="in-bytes-keygen-t2-n3-f1-set65"></a>in-bytes-keygen | 86.4 kB | 86.4 kB | 86.4 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-set65"></a>in-bytes-later | 13.4 kB | 13.2 kB | 13.7 kB | mean | 900 |
| <a id="in-bytes-offline-t2-n3-f1-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t2-n3-f1-set65"></a>in-bytes-online | 13.3 kB | 13.1 kB | 13.6 kB | mean | 900 |
| <a id="pk-bytes-t2-n3-f1-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t2-n3-f1-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t2-n3-f1-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t2-n3-f1-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t2-n3-f1-set65"></a>rounds-online | 3.37 | 3.31 | 3.45 | mean | 900 |
| <a id="rounds-online-p90-t2-n3-f1-set65"></a>rounds-online-p90 | 3.3 | 3 | 12 | p90 | 900 |
| <a id="store-t2-n3-f1-set65"></a>store | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-set65"></a>store-pool | 68.4 kB | 68.4 kB | 68.4 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-set65"></a>verify-time | 205 µs | 204 µs | 205 µs | median | 992 |
| <a id="wall-t2-n3-f1-set65"></a>wall | 5.72 ms | 5.68 ms | 5.76 ms | median | 900 |
| <a id="wall-first-t2-n3-f1-set65"></a>wall-first | 5.28 ms | 5.26 ms | 5.3 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-set65"></a>wall-keygen | 26.7 ms | 26.5 ms | 27.1 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-set65"></a>wall-offline | 1.6 ms | 1.6 ms | 1.61 ms | median | 900 |
| <a id="wall-online-t2-n3-f1-set65"></a>wall-online | 4.11 ms | 4.07 ms | 4.15 ms | median | 900 |
| <a id="wall-online-p90-t2-n3-f1-set65"></a>wall-online-p90 | 4.27 ms | 3.56 ms | 18.4 ms | p90 | 900 |

<a id="t2-n3-f1-set87"></a>

## t = 2, n = 3, f = 1, set = 87

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-set87"></a>accept | 0.467 | 0.456 | 0.476 | mean | 4775 |
| <a id="bytes-first-t2-n3-f1-set87"></a>bytes-first | 21.6 kB | 18.2 kB | 23.3 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-set87"></a>bytes-keygen | 31.3 kB | 31.3 kB | 31.3 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-set87"></a>bytes-later | 26.4 kB | 26.1 kB | 26.6 kB | mean | 900 |
| <a id="bytes-offline-t2-n3-f1-set87"></a>bytes-offline | 12.9 kB | 12.9 kB | 12.9 kB | mean | 900 |
| <a id="bytes-online-t2-n3-f1-set87"></a>bytes-online | 13.4 kB | 13.2 kB | 13.6 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-set87"></a>coordinator-bytes-keygen | 281 kB | 281 kB | 281 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-set87"></a>coordinator-bytes-later | 28.3 kB | 28.1 kB | 28.5 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t2-n3-f1-set87"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t2-n3-f1-set87"></a>coordinator-bytes-online | 28.1 kB | 27.9 kB | 28.3 kB | mean | 900 |
| <a id="cpu-coordinator-t2-n3-f1-set87"></a>cpu-coordinator | 2.06 ms | 2.05 ms | 2.07 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-set87"></a>cpu-coordinator-keygen | 8.45 ms | 8.44 ms | 8.46 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-set87"></a>cpu-coordinator-offline | 57.1 µs | 56.4 µs | 57.4 µs | median | 900 |
| <a id="cpu-coordinator-online-t2-n3-f1-set87"></a>cpu-coordinator-online | 2 ms | 1.99 ms | 2.01 ms | median | 900 |
| <a id="cpu-party-t2-n3-f1-set87"></a>cpu-party | 4.07 ms | 4.06 ms | 4.09 ms | median | 900 |
| <a id="cpu-party-keygen-t2-n3-f1-set87"></a>cpu-party-keygen | 17.6 ms | 17.6 ms | 17.6 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-set87"></a>cpu-party-mean | 4.05 ms | 4.04 ms | 4.07 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-set87"></a>cpu-party-mean-keygen | 17.3 ms | 17.1 ms | 17.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-set87"></a>cpu-party-mean-offline | 1.76 ms | 1.76 ms | 1.76 ms | median | 900 |
| <a id="cpu-party-mean-online-t2-n3-f1-set87"></a>cpu-party-mean-online | 2.28 ms | 2.27 ms | 2.3 ms | median | 900 |
| <a id="cpu-party-offline-t2-n3-f1-set87"></a>cpu-party-offline | 1.78 ms | 1.78 ms | 1.78 ms | median | 900 |
| <a id="cpu-party-online-t2-n3-f1-set87"></a>cpu-party-online | 2.28 ms | 2.27 ms | 2.31 ms | median | 900 |
| <a id="in-bytes-keygen-t2-n3-f1-set87"></a>in-bytes-keygen | 95.3 kB | 95.3 kB | 95.3 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-set87"></a>in-bytes-later | 14.1 kB | 14 kB | 14.3 kB | mean | 900 |
| <a id="in-bytes-offline-t2-n3-f1-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t2-n3-f1-set87"></a>in-bytes-online | 14 kB | 13.9 kB | 14.2 kB | mean | 900 |
| <a id="pk-bytes-t2-n3-f1-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t2-n3-f1-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t2-n3-f1-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t2-n3-f1-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t2-n3-f1-set87"></a>rounds-online | 3.2 | 3.18 | 3.22 | mean | 900 |
| <a id="rounds-online-p90-t2-n3-f1-set87"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 900 |
| <a id="store-t2-n3-f1-set87"></a>store | 54.5 kB | 54.5 kB | 54.5 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-set87"></a>store-pool | 77.6 kB | 77.6 kB | 77.6 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-set87"></a>verify-time | 322 µs | 321 µs | 322 µs | median | 496 |
| <a id="wall-t2-n3-f1-set87"></a>wall | 6.14 ms | 6.13 ms | 6.17 ms | median | 900 |
| <a id="wall-first-t2-n3-f1-set87"></a>wall-first | 5.82 ms | 5.78 ms | 5.84 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-set87"></a>wall-keygen | 27.2 ms | 27 ms | 27.3 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-set87"></a>wall-offline | 1.84 ms | 1.84 ms | 1.84 ms | median | 900 |
| <a id="wall-online-t2-n3-f1-set87"></a>wall-online | 4.29 ms | 4.29 ms | 4.33 ms | median | 900 |
| <a id="wall-online-p90-t2-n3-f1-set87"></a>wall-online-p90 | 4.21 ms | 3.98 ms | 9.98 ms | p90 | 900 |

<a id="t3-n5-f2-set65"></a>

## t = 3, n = 5, f = 2, set = 65

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set65"></a>accept | 0.09 | 0.0874 | 0.0939 | mean | 28280 |
| <a id="bytes-first-t3-n5-f2-set65"></a>bytes-first | 66.3 kB | 61.4 kB | 68.7 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set65"></a>bytes-keygen | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set65"></a>bytes-later | 70.3 kB | 69.7 kB | 70.7 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set65"></a>bytes-offline | 53.9 kB | 53.9 kB | 53.9 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set65"></a>bytes-online | 16.4 kB | 15.8 kB | 16.8 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set65"></a>coordinator-bytes-keygen | 941 kB | 941 kB | 941 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set65"></a>coordinator-bytes-later | 183 kB | 182 kB | 184 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set65"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set65"></a>coordinator-bytes-online | 183 kB | 182 kB | 184 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set65"></a>cpu-coordinator | 8.47 ms | 8.42 ms | 8.52 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set65"></a>cpu-coordinator-keygen | 10.1 ms | 10 ms | 10.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set65"></a>cpu-coordinator-offline | 285 µs | 285 µs | 287 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set65"></a>cpu-coordinator-online | 8.18 ms | 8.13 ms | 8.24 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set65"></a>cpu-party | 17.1 ms | 17.1 ms | 17.2 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set65"></a>cpu-party-keygen | 22.8 ms | 22.5 ms | 23.1 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set65"></a>cpu-party-mean | 17.1 ms | 17.1 ms | 17.2 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set65"></a>cpu-party-mean-keygen | 22.2 ms | 21.9 ms | 22.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set65"></a>cpu-party-mean-offline | 7 ms | 7 ms | 7.02 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set65"></a>cpu-party-mean-online | 10.1 ms | 10.1 ms | 10.2 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set65"></a>cpu-party-offline | 7.02 ms | 7.02 ms | 7.03 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set65"></a>cpu-party-online | 10.1 ms | 10.1 ms | 10.2 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set65"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set65"></a>in-bytes-later | 61 kB | 60.7 kB | 61.5 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set65"></a>in-bytes-online | 61 kB | 60.6 kB | 61.4 kB | mean | 900 |
| <a id="pk-bytes-t3-n5-f2-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f2-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set65"></a>rounds-online | 3.41 | 3.39 | 3.44 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set65"></a>rounds-online-p90 | 6 | 3 | 12 | p90 | 900 |
| <a id="store-t3-n5-f2-set65"></a>store | 107 kB | 107 kB | 107 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set65"></a>store-pool | 317 kB | 317 kB | 317 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-set65"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="wall-t3-n5-f2-set65"></a>wall | 25.7 ms | 25.6 ms | 25.8 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set65"></a>wall-first | 23.1 ms | 23 ms | 23.3 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set65"></a>wall-keygen | 34.8 ms | 34.6 ms | 34.9 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set65"></a>wall-offline | 7.32 ms | 7.31 ms | 7.33 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set65"></a>wall-online | 18.4 ms | 18.3 ms | 18.5 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set65"></a>wall-online-p90 | 38 ms | 15.7 ms | 83.2 ms | p90 | 900 |

<a id="t3-n5-f2-set87"></a>

## t = 3, n = 5, f = 2, set = 87

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set87"></a>accept | 0.168 | 0.165 | 0.173 | mean | 13818 |
| <a id="bytes-first-t3-n5-f2-set87"></a>bytes-first | 63.5 kB | 46.4 kB | 87.6 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set87"></a>bytes-keygen | 58.9 kB | 58.9 kB | 58.9 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set87"></a>bytes-later | 52.3 kB | 51.5 kB | 52.8 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set87"></a>bytes-offline | 36 kB | 36 kB | 36 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set87"></a>bytes-online | 16.4 kB | 15.6 kB | 16.9 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set87"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set87"></a>coordinator-bytes-later | 120 kB | 118 kB | 121 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set87"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set87"></a>coordinator-bytes-online | 120 kB | 118 kB | 121 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set87"></a>cpu-coordinator | 5.72 ms | 5.65 ms | 5.72 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set87"></a>cpu-coordinator-keygen | 10.2 ms | 10.2 ms | 10.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set87"></a>cpu-coordinator-offline | 190 µs | 190 µs | 191 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set87"></a>cpu-coordinator-online | 5.53 ms | 5.46 ms | 5.53 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set87"></a>cpu-party | 11.6 ms | 11.5 ms | 11.7 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set87"></a>cpu-party-keygen | 24.6 ms | 24.6 ms | 25 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set87"></a>cpu-party-mean | 11.6 ms | 11.5 ms | 11.6 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set87"></a>cpu-party-mean-keygen | 24 ms | 24 ms | 24.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set87"></a>cpu-party-mean-offline | 4.89 ms | 4.89 ms | 4.89 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set87"></a>cpu-party-mean-online | 6.7 ms | 6.58 ms | 6.73 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set87"></a>cpu-party-offline | 4.9 ms | 4.9 ms | 4.9 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set87"></a>cpu-party-online | 6.73 ms | 6.6 ms | 6.76 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set87"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set87"></a>in-bytes-later | 40 kB | 39.4 kB | 40.4 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set87"></a>in-bytes-online | 39.9 kB | 39.3 kB | 40.3 kB | mean | 900 |
| <a id="pk-bytes-t3-n5-f2-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f2-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set87"></a>rounds-online | 3.31 | 3.25 | 3.35 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set87"></a>rounds-online-p90 | 3 | 3 | 11 | p90 | 900 |
| <a id="store-t3-n5-f2-set87"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set87"></a>store-pool | 216 kB | 216 kB | 216 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-set87"></a>verify-time | 321 µs | 321 µs | 322 µs | median | 496 |
| <a id="wall-t3-n5-f2-set87"></a>wall | 17.5 ms | 17.3 ms | 17.5 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set87"></a>wall-first | 16.1 ms | 16 ms | 23.7 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set87"></a>wall-keygen | 37.1 ms | 37 ms | 37.8 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set87"></a>wall-offline | 5.18 ms | 5.17 ms | 5.18 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set87"></a>wall-online | 12.3 ms | 12.1 ms | 12.4 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set87"></a>wall-online-p90 | 11.2 ms | 10.8 ms | 42.1 ms | p90 | 900 |

<a id="t4-n5-f3-set65"></a>

## t = 4, n = 5, f = 3, set = 65

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set65"></a>accept | 0.034 | 0.033 | 0.0357 | mean | 80028 |
| <a id="bytes-first-t4-n5-f3-set65"></a>bytes-first | 165 kB | 165 kB | 165 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set65"></a>bytes-keygen | 40.9 kB | 40.9 kB | 40.9 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set65"></a>bytes-later | 181 kB | 175 kB | 186 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set65"></a>bytes-offline | 150 kB | 150 kB | 150 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set65"></a>bytes-online | 31.3 kB | 24.9 kB | 36.5 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set65"></a>coordinator-bytes-keygen | 940 kB | 940 kB | 940 kB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set65"></a>coordinator-bytes-later | 686 kB | 660 kB | 706 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set65"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set65"></a>coordinator-bytes-online | 686 kB | 660 kB | 706 kB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set65"></a>cpu-coordinator | 25.4 ms | 24.8 ms | 25.6 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set65"></a>cpu-coordinator-keygen | 9.76 ms | 9.67 ms | 9.77 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set65"></a>cpu-coordinator-offline | 1.09 ms | 1.08 ms | 1.11 ms | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set65"></a>cpu-coordinator-online | 24.3 ms | 23.7 ms | 24.5 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set65"></a>cpu-party | 49.4 ms | 48.2 ms | 49.8 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set65"></a>cpu-party-keygen | 20.4 ms | 20 ms | 20.5 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set65"></a>cpu-party-mean | 49.4 ms | 48.2 ms | 49.8 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set65"></a>cpu-party-mean-keygen | 19.6 ms | 19.5 ms | 19.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set65"></a>cpu-party-mean-offline | 19.5 ms | 19.5 ms | 19.5 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set65"></a>cpu-party-mean-online | 29.8 ms | 28.7 ms | 30.3 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set65"></a>cpu-party-offline | 19.5 ms | 19.5 ms | 19.5 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set65"></a>cpu-party-online | 29.9 ms | 28.7 ms | 30.3 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set65"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set65"></a>in-bytes-later | 172 kB | 165 kB | 177 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set65"></a>in-bytes-online | 171 kB | 165 kB | 177 kB | mean | 900 |
| <a id="pk-bytes-t4-n5-f3-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t4-n5-f3-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set65"></a>rounds-online | 3.48 | 3.34 | 3.59 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set65"></a>rounds-online-p90 | 6 | 3 | 15 | p90 | 900 |
| <a id="store-t4-n5-f3-set65"></a>store | 106 kB | 106 kB | 106 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set65"></a>store-pool | 884 kB | 884 kB | 884 kB | mean | 1 |
| <a id="verify-bytes-t4-n5-f3-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t4-n5-f3-set65"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t4-n5-f3-set65"></a>wall | 75 ms | 73.2 ms | 75.7 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set65"></a>wall-first | 65.5 ms | 65.4 ms | 65.6 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set65"></a>wall-keygen | 31.4 ms | 31.1 ms | 31.4 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set65"></a>wall-offline | 20.6 ms | 20.6 ms | 20.7 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set65"></a>wall-online | 54.3 ms | 52.6 ms | 55 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set65"></a>wall-online-p90 | 109 ms | 44.5 ms | 240 ms | p90 | 900 |

<a id="t4-n5-f3-set87"></a>

## t = 4, n = 5, f = 3, set = 87

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set87"></a>accept | 0.0847 | 0.0821 | 0.0862 | mean | 29120 |
| <a id="bytes-first-t4-n5-f3-set87"></a>bytes-first | 113 kB | 82.2 kB | 164 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set87"></a>bytes-keygen | 46.8 kB | 46.8 kB | 46.8 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set87"></a>bytes-later | 96.4 kB | 95.5 kB | 97.5 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set87"></a>bytes-offline | 71.8 kB | 71.8 kB | 71.8 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set87"></a>bytes-online | 24.6 kB | 23.7 kB | 25.6 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set87"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set87"></a>coordinator-bytes-later | 335 kB | 331 kB | 337 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set87"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set87"></a>coordinator-bytes-online | 334 kB | 331 kB | 337 kB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set87"></a>cpu-coordinator | 12.6 ms | 12.6 ms | 12.8 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set87"></a>cpu-coordinator-keygen | 11.2 ms | 11.1 ms | 11.8 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set87"></a>cpu-coordinator-offline | 541 µs | 524 µs | 555 µs | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set87"></a>cpu-coordinator-online | 12.1 ms | 12 ms | 12.2 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set87"></a>cpu-party | 24.7 ms | 24.5 ms | 25 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set87"></a>cpu-party-keygen | 24.3 ms | 24 ms | 25.1 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set87"></a>cpu-party-mean | 24.6 ms | 24.5 ms | 24.9 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set87"></a>cpu-party-mean-keygen | 23.2 ms | 23 ms | 23.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set87"></a>cpu-party-mean-offline | 9.73 ms | 9.66 ms | 9.87 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set87"></a>cpu-party-mean-online | 15 ms | 14.9 ms | 15.1 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set87"></a>cpu-party-offline | 9.75 ms | 9.69 ms | 9.9 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set87"></a>cpu-party-online | 15.1 ms | 14.9 ms | 15.2 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set87"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set87"></a>in-bytes-later | 83.7 kB | 82.8 kB | 84.3 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set87"></a>in-bytes-online | 83.6 kB | 82.7 kB | 84.2 kB | mean | 900 |
| <a id="pk-bytes-t4-n5-f3-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t4-n5-f3-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set87"></a>rounds-online | 3.52 | 3.49 | 3.54 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set87"></a>rounds-online-p90 | 6 | 3 | 12 | p90 | 900 |
| <a id="store-t4-n5-f3-set87"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set87"></a>store-pool | 432 kB | 432 kB | 432 kB | mean | 1 |
| <a id="verify-bytes-t4-n5-f3-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t4-n5-f3-set87"></a>verify-time | 320 µs | 320 µs | 321 µs | median | 496 |
| <a id="wall-t4-n5-f3-set87"></a>wall | 37.5 ms | 37.4 ms | 38 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set87"></a>wall-first | 32.7 ms | 32.4 ms | 50.4 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set87"></a>wall-keygen | 37.4 ms | 36.8 ms | 38.6 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set87"></a>wall-offline | 10.4 ms | 10.3 ms | 10.5 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set87"></a>wall-online | 27.4 ms | 27.1 ms | 27.6 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set87"></a>wall-online-p90 | 53.8 ms | 22.4 ms | 121 ms | p90 | 900 |

<a id="t5-n5-f4-set65"></a>

## t = 5, n = 5, f = 4, set = 65

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set65"></a>accept | 0.0296 | 0.029 | 0.0302 | mean | 92649 |
| <a id="bytes-first-t5-n5-f4-set65"></a>bytes-first | 239 kB | 182 kB | 353 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set65"></a>bytes-keygen | 27.5 kB | 27.5 kB | 27.5 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set65"></a>bytes-later | 208 kB | 206 kB | 210 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set65"></a>bytes-offline | 171 kB | 171 kB | 171 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set65"></a>bytes-online | 37.3 kB | 35.1 kB | 39.2 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set65"></a>coordinator-bytes-keygen | 717 kB | 717 kB | 717 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set65"></a>coordinator-bytes-later | 993 kB | 985 kB | 1 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set65"></a>coordinator-bytes-offline | 480 B | 480 B | 480 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set65"></a>coordinator-bytes-online | 993 kB | 984 kB | 1 MB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set65"></a>cpu-coordinator | 30.8 ms | 30.6 ms | 30.9 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set65"></a>cpu-coordinator-keygen | 10.2 ms | 10.2 ms | 10.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set65"></a>cpu-coordinator-offline | 1.54 ms | 1.53 ms | 1.57 ms | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set65"></a>cpu-coordinator-online | 29.2 ms | 29 ms | 29.3 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set65"></a>cpu-party | 58 ms | 57.7 ms | 58.1 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set65"></a>cpu-party-keygen | 17.3 ms | 17.2 ms | 17.8 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set65"></a>cpu-party-mean | 57.6 ms | 57.2 ms | 57.7 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set65"></a>cpu-party-mean-keygen | 17.1 ms | 17 ms | 17.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set65"></a>cpu-party-mean-offline | 22.3 ms | 22.3 ms | 22.3 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set65"></a>cpu-party-mean-online | 35.3 ms | 35 ms | 35.4 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set65"></a>cpu-party-offline | 22.4 ms | 22.4 ms | 22.4 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set65"></a>cpu-party-online | 35.5 ms | 35.3 ms | 35.7 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set65"></a>in-bytes-keygen | 146 kB | 146 kB | 146 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set65"></a>in-bytes-later | 199 kB | 197 kB | 200 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set65"></a>in-bytes-online | 199 kB | 197 kB | 200 kB | mean | 900 |
| <a id="pk-bytes-t5-n5-f4-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t5-n5-f4-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set65"></a>rounds-online | 3.54 | 3.49 | 3.58 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set65"></a>rounds-online-p90 | 6 | 3 | 14 | p90 | 900 |
| <a id="store-t5-n5-f4-set65"></a>store | 83.8 kB | 83.8 kB | 83.8 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set65"></a>store-pool | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="verify-bytes-t5-n5-f4-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f4-set65"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="wall-t5-n5-f4-set65"></a>wall | 89.1 ms | 88.7 ms | 89.5 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set65"></a>wall-first | 77.2 ms | 77.1 ms | 115 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set65"></a>wall-keygen | 29.1 ms | 29 ms | 29.4 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set65"></a>wall-offline | 24.1 ms | 24.1 ms | 24.2 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set65"></a>wall-online | 64.9 ms | 64.5 ms | 65.3 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set65"></a>wall-online-p90 | 128 ms | 52.8 ms | 285 ms | p90 | 900 |

<a id="t5-n5-f4-set87"></a>

## t = 5, n = 5, f = 4, set = 87

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set87"></a>accept | 0.0806 | 0.0782 | 0.0821 | mean | 32544 |
| <a id="bytes-first-t5-n5-f4-set87"></a>bytes-first | 99.3 kB | 97.6 kB | 103 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set87"></a>bytes-keygen | 28.9 kB | 28.9 kB | 28.9 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set87"></a>bytes-later | 107 kB | 105 kB | 108 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set87"></a>bytes-offline | 82 kB | 82 kB | 82 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set87"></a>bytes-online | 24.7 kB | 23.1 kB | 26.1 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set87"></a>coordinator-bytes-keygen | 790 kB | 790 kB | 790 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set87"></a>coordinator-bytes-later | 468 kB | 459 kB | 475 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set87"></a>coordinator-bytes-offline | 480 B | 480 B | 480 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set87"></a>coordinator-bytes-online | 467 kB | 459 kB | 474 kB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set87"></a>cpu-coordinator | 14.7 ms | 14.6 ms | 14.8 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set87"></a>cpu-coordinator-keygen | 10.3 ms | 10.3 ms | 10.4 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set87"></a>cpu-coordinator-offline | 705 µs | 699 µs | 713 µs | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set87"></a>cpu-coordinator-online | 14 ms | 13.9 ms | 14.1 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set87"></a>cpu-party | 28.1 ms | 27.8 ms | 28.2 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set87"></a>cpu-party-keygen | 18 ms | 18 ms | 18.1 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set87"></a>cpu-party-mean | 28 ms | 27.7 ms | 28.1 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set87"></a>cpu-party-mean-keygen | 17.5 ms | 17.4 ms | 17.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set87"></a>cpu-party-mean-offline | 11 ms | 11 ms | 11 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set87"></a>cpu-party-mean-online | 17 ms | 16.7 ms | 17.1 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set87"></a>cpu-party-offline | 11 ms | 11 ms | 11.1 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set87"></a>cpu-party-online | 17 ms | 16.7 ms | 17.2 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set87"></a>in-bytes-keygen | 161 kB | 161 kB | 161 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set87"></a>in-bytes-later | 93.5 kB | 91.9 kB | 94.9 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set87"></a>in-bytes-online | 93.4 kB | 91.8 kB | 94.8 kB | mean | 900 |
| <a id="pk-bytes-t5-n5-f4-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t5-n5-f4-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set87"></a>rounds-online | 3.44 | 3.38 | 3.49 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set87"></a>rounds-online-p90 | 6 | 3 | 14 | p90 | 900 |
| <a id="store-t5-n5-f4-set87"></a>store | 91.1 kB | 91.1 kB | 91.1 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set87"></a>store-pool | 494 kB | 494 kB | 494 kB | mean | 1 |
| <a id="verify-bytes-t5-n5-f4-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t5-n5-f4-set87"></a>verify-time | 321 µs | 320 µs | 321 µs | median | 496 |
| <a id="wall-t5-n5-f4-set87"></a>wall | 43.6 ms | 43 ms | 43.8 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set87"></a>wall-first | 38.4 ms | 38.3 ms | 38.5 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set87"></a>wall-keygen | 29.6 ms | 29.6 ms | 29.7 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set87"></a>wall-offline | 12 ms | 11.9 ms | 12 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set87"></a>wall-online | 31.6 ms | 31 ms | 31.8 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set87"></a>wall-online-p90 | 62.6 ms | 26.4 ms | 143 ms | p90 | 900 |
