# Measured costs: Rime

Suites 1 (ML-DSA-65) and 3 (ML-DSA-87). The row store omits gid (64 B) and the host's trusted copy of the description (13.0 kB at five parties). See the [page](../../ideas/test-split/rime.md), [specification](../../specs/rime.md), [rime](../../code/rime).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *K*: attempts in one session; *small session*: fewer attempts in a session; *local signer first*: the option of wanted attempts, in which a signer beside the coordinator answers first and the others answer only on the attempts that it flags.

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
| <a id="accept-t2-n3-f1-set65"></a>accept | 0.352 | 0.346 | 0.36 | mean | 12642 |
| <a id="bytes-first-t2-n3-f1-set65"></a>bytes-first | 62.7 kB | 60.2 kB | 63.9 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-set65"></a>bytes-keygen | 28.4 kB | 28.4 kB | 28.4 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-set65"></a>bytes-later | 58.1 kB | 57.9 kB | 58.2 kB | mean | 900 |
| <a id="bytes-offline-t2-n3-f1-set65"></a>bytes-offline | 27 kB | 27 kB | 27 kB | mean | 900 |
| <a id="bytes-online-t2-n3-f1-set65"></a>bytes-online | 31 kB | 30.9 kB | 31.2 kB | mean | 900 |
| <a id="bytes-online-on-turn-t2-n3-f1-set65"></a>bytes-online-on-turn | 34.6 kB | 34.4 kB | 34.8 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-set65"></a>coordinator-bytes-keygen | 254 kB | 254 kB | 254 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-set65"></a>coordinator-bytes-later | 54.9 kB | 54.9 kB | 54.9 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t2-n3-f1-set65"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t2-n3-f1-set65"></a>coordinator-bytes-online | 54.7 kB | 54.7 kB | 54.7 kB | mean | 900 |
| <a id="cpu-coordinator-t2-n3-f1-set65"></a>cpu-coordinator | 3.79 ms | 3.79 ms | 3.82 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-set65"></a>cpu-coordinator-keygen | 8.77 ms | 8.69 ms | 8.91 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-set65"></a>cpu-coordinator-offline | 114 µs | 113 µs | 115 µs | median | 900 |
| <a id="cpu-coordinator-online-t2-n3-f1-set65"></a>cpu-coordinator-online | 3.68 ms | 3.68 ms | 3.71 ms | median | 900 |
| <a id="cpu-party-t2-n3-f1-set65"></a>cpu-party | 8.12 ms | 8.1 ms | 8.13 ms | median | 900 |
| <a id="cpu-party-keygen-t2-n3-f1-set65"></a>cpu-party-keygen | 17.6 ms | 17.2 ms | 17.8 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-set65"></a>cpu-party-mean | 8.11 ms | 8.1 ms | 8.12 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-set65"></a>cpu-party-mean-keygen | 16.9 ms | 16.7 ms | 17.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-set65"></a>cpu-party-mean-offline | 3.62 ms | 3.62 ms | 3.63 ms | median | 900 |
| <a id="cpu-party-mean-online-t2-n3-f1-set65"></a>cpu-party-mean-online | 4.48 ms | 4.48 ms | 4.49 ms | median | 900 |
| <a id="cpu-party-offline-t2-n3-f1-set65"></a>cpu-party-offline | 3.63 ms | 3.62 ms | 3.63 ms | median | 900 |
| <a id="cpu-party-online-t2-n3-f1-set65"></a>cpu-party-online | 4.49 ms | 4.48 ms | 4.5 ms | median | 900 |
| <a id="in-bytes-keygen-t2-n3-f1-set65"></a>in-bytes-keygen | 86.4 kB | 86.4 kB | 86.4 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-set65"></a>in-bytes-later | 27.4 kB | 27.4 kB | 27.4 kB | mean | 900 |
| <a id="in-bytes-offline-t2-n3-f1-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t2-n3-f1-set65"></a>in-bytes-online | 27.3 kB | 27.3 kB | 27.3 kB | mean | 900 |
| <a id="pk-bytes-t2-n3-f1-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t2-n3-f1-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t2-n3-f1-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t2-n3-f1-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t2-n3-f1-set65"></a>rounds-online | 2.01 | 2.01 | 2.01 | mean | 900 |
| <a id="rounds-online-p90-t2-n3-f1-set65"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t2-n3-f1-set65"></a>store | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-set65"></a>store-pool | 159 kB | 159 kB | 159 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-set65"></a>verify-time | 205 µs | 205 µs | 205 µs | median | 992 |
| <a id="wall-t2-n3-f1-set65"></a>wall | 12 ms | 12 ms | 12 ms | median | 900 |
| <a id="wall-first-t2-n3-f1-set65"></a>wall-first | 12.1 ms | 12 ms | 12.4 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-set65"></a>wall-keygen | 27 ms | 26.8 ms | 27.5 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-set65"></a>wall-offline | 3.74 ms | 3.73 ms | 3.75 ms | median | 900 |
| <a id="wall-online-t2-n3-f1-set65"></a>wall-online | 8.23 ms | 8.22 ms | 8.26 ms | median | 900 |
| <a id="wall-online-p90-t2-n3-f1-set65"></a>wall-online-p90 | 8.37 ms | 8.2 ms | 19.9 ms | p90 | 900 |

<a id="t2-n3-f1-set87"></a>

## t = 2, n = 3, f = 1, set = 87

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-set87"></a>accept | 0.457 | 0.448 | 0.466 | mean | 9040 |
| <a id="bytes-first-t2-n3-f1-set87"></a>bytes-first | 65.3 kB | 56.8 kB | 72.2 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-set87"></a>bytes-keygen | 31.3 kB | 31.3 kB | 31.3 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-set87"></a>bytes-later | 61.2 kB | 60.6 kB | 61.5 kB | mean | 900 |
| <a id="bytes-offline-t2-n3-f1-set87"></a>bytes-offline | 25.7 kB | 25.7 kB | 25.7 kB | mean | 900 |
| <a id="bytes-online-t2-n3-f1-set87"></a>bytes-online | 35.5 kB | 34.9 kB | 35.8 kB | mean | 900 |
| <a id="bytes-online-on-turn-t2-n3-f1-set87"></a>bytes-online-on-turn | 39.5 kB | 39.2 kB | 39.9 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-set87"></a>coordinator-bytes-keygen | 281 kB | 281 kB | 281 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-set87"></a>coordinator-bytes-later | 52.4 kB | 52.3 kB | 52.5 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t2-n3-f1-set87"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t2-n3-f1-set87"></a>coordinator-bytes-online | 52.2 kB | 52.1 kB | 52.3 kB | mean | 900 |
| <a id="cpu-coordinator-t2-n3-f1-set87"></a>cpu-coordinator | 3.7 ms | 3.69 ms | 3.7 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-set87"></a>cpu-coordinator-keygen | 8.58 ms | 8.55 ms | 8.7 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-set87"></a>cpu-coordinator-offline | 107 µs | 107 µs | 108 µs | median | 900 |
| <a id="cpu-coordinator-online-t2-n3-f1-set87"></a>cpu-coordinator-online | 3.59 ms | 3.58 ms | 3.59 ms | median | 900 |
| <a id="cpu-party-t2-n3-f1-set87"></a>cpu-party | 7.84 ms | 7.84 ms | 7.84 ms | median | 900 |
| <a id="cpu-party-keygen-t2-n3-f1-set87"></a>cpu-party-keygen | 17.6 ms | 17.5 ms | 17.6 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-set87"></a>cpu-party-mean | 7.82 ms | 7.82 ms | 7.83 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-set87"></a>cpu-party-mean-keygen | 17.3 ms | 17.2 ms | 17.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-set87"></a>cpu-party-mean-offline | 3.55 ms | 3.55 ms | 3.55 ms | median | 900 |
| <a id="cpu-party-mean-online-t2-n3-f1-set87"></a>cpu-party-mean-online | 4.28 ms | 4.27 ms | 4.28 ms | median | 900 |
| <a id="cpu-party-offline-t2-n3-f1-set87"></a>cpu-party-offline | 3.55 ms | 3.55 ms | 3.56 ms | median | 900 |
| <a id="cpu-party-online-t2-n3-f1-set87"></a>cpu-party-online | 4.29 ms | 4.28 ms | 4.29 ms | median | 900 |
| <a id="in-bytes-keygen-t2-n3-f1-set87"></a>in-bytes-keygen | 95.3 kB | 95.3 kB | 95.3 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-set87"></a>in-bytes-later | 26.2 kB | 26.1 kB | 26.2 kB | mean | 900 |
| <a id="in-bytes-offline-t2-n3-f1-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t2-n3-f1-set87"></a>in-bytes-online | 26.1 kB | 26.1 kB | 26.1 kB | mean | 900 |
| <a id="pk-bytes-t2-n3-f1-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t2-n3-f1-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t2-n3-f1-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t2-n3-f1-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t2-n3-f1-set87"></a>rounds-online | 2.01 | 2.01 | 2.02 | mean | 900 |
| <a id="rounds-online-p90-t2-n3-f1-set87"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t2-n3-f1-set87"></a>store | 54.5 kB | 54.5 kB | 54.5 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-set87"></a>store-pool | 155 kB | 155 kB | 155 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-set87"></a>verify-time | 322 µs | 322 µs | 323 µs | median | 496 |
| <a id="wall-t2-n3-f1-set87"></a>wall | 11.6 ms | 11.6 ms | 11.6 ms | median | 900 |
| <a id="wall-first-t2-n3-f1-set87"></a>wall-first | 11.8 ms | 11.7 ms | 11.8 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-set87"></a>wall-keygen | 27.2 ms | 27.1 ms | 27.3 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-set87"></a>wall-offline | 3.68 ms | 3.67 ms | 3.68 ms | median | 900 |
| <a id="wall-online-t2-n3-f1-set87"></a>wall-online | 7.93 ms | 7.93 ms | 7.94 ms | median | 900 |
| <a id="wall-online-p90-t2-n3-f1-set87"></a>wall-online-p90 | 8.09 ms | 7.87 ms | 19 ms | p90 | 900 |

<a id="t3-n5-f2-set65-k28-option-local-signer-first"></a>

## t = 3, n = 5, f = 2, set = 65, K = 28, option = local signer first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set65-k28-option-local-signer-first"></a>accept | 0.0853 | 0.0822 | 0.0906 | mean | 28756 |
| <a id="bytes-first-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-first | 100 kB | 72.4 kB | 148 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-keygen | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-later | 84.7 kB | 82.1 kB | 86.4 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-offline | 53.9 kB | 53.9 kB | 53.9 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-online | 30.8 kB | 28.2 kB | 32.5 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set65-k28-option-local-signer-first"></a>bytes-online-on-turn | 34.3 kB | 32 kB | 35.8 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>coordinator-bytes-keygen | 941 kB | 941 kB | 941 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set65-k28-option-local-signer-first"></a>coordinator-bytes-later | 124 kB | 120 kB | 126 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>coordinator-bytes-online | 124 kB | 120 kB | 126 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-coordinator | 20.1 ms | 19.7 ms | 20.2 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-coordinator-keygen | 10 ms | 10 ms | 10.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-coordinator-offline | 7.37 ms | 7.37 ms | 7.38 ms | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-coordinator-online | 12.8 ms | 12.3 ms | 12.8 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party | 17.4 ms | 17 ms | 17.4 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-keygen | 23.4 ms | 23.2 ms | 23.4 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-mean | 17.4 ms | 17 ms | 17.4 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-mean-keygen | 22.3 ms | 22.2 ms | 22.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-mean-offline | 6.99 ms | 6.99 ms | 6.99 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-mean-online | 10.4 ms | 9.97 ms | 10.4 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-offline | 6.99 ms | 6.99 ms | 6.99 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>cpu-party-online | 10.4 ms | 9.98 ms | 10.4 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set65-k28-option-local-signer-first"></a>in-bytes-later | 62 kB | 60 kB | 63.2 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>in-bytes-online | 61.9 kB | 59.9 kB | 63.1 kB | mean | 900 |
| <a id="rounds-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set65-k28-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>rounds-online | 2.42 | 2.31 | 2.49 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set65-k28-option-local-signer-first"></a>rounds-online-p90 | 5 | 2 | 11 | p90 | 900 |
| <a id="store-t3-n5-f2-set65-k28-option-local-signer-first"></a>store | 107 kB | 107 kB | 107 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set65-k28-option-local-signer-first"></a>store-pool | 317 kB | 317 kB | 317 kB | mean | 1 |
| <a id="wall-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall | 37.6 ms | 36.8 ms | 37.7 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall-first | 32.6 ms | 32.3 ms | 49 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall-keygen | 35.9 ms | 35.5 ms | 35.9 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall-offline | 14.4 ms | 14.4 ms | 14.4 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall-online | 23.3 ms | 22.4 ms | 23.4 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set65-k28-option-local-signer-first"></a>wall-online-p90 | 49.6 ms | 18.4 ms | 114 ms | p90 | 900 |

<a id="t3-n5-f2-set65-k28-option-small-session"></a>

## t = 3, n = 5, f = 2, set = 65, K = 28, option = small session

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set65-k28-option-small-session"></a>accept | 0.0861 | 0.0826 | 0.0878 | mean | 28672 |
| <a id="bytes-first-t3-n5-f2-set65-k28-option-small-session"></a>bytes-first | 149 kB | 113 kB | 211 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set65-k28-option-small-session"></a>bytes-keygen | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set65-k28-option-small-session"></a>bytes-later | 113 kB | 113 kB | 114 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set65-k28-option-small-session"></a>bytes-offline | 53.9 kB | 53.9 kB | 53.9 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set65-k28-option-small-session"></a>bytes-online | 59.4 kB | 58.8 kB | 59.9 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set65-k28-option-small-session"></a>bytes-online-on-turn | 67.7 kB | 67 kB | 68.4 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set65-k28-option-small-session"></a>coordinator-bytes-keygen | 941 kB | 941 kB | 941 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set65-k28-option-small-session"></a>coordinator-bytes-later | 185 kB | 184 kB | 187 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set65-k28-option-small-session"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set65-k28-option-small-session"></a>coordinator-bytes-online | 185 kB | 183 kB | 187 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set65-k28-option-small-session"></a>cpu-coordinator | 8.66 ms | 8.59 ms | 8.69 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set65-k28-option-small-session"></a>cpu-coordinator-keygen | 10.1 ms | 10.1 ms | 10.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set65-k28-option-small-session"></a>cpu-coordinator-offline | 283 µs | 282 µs | 283 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set65-k28-option-small-session"></a>cpu-coordinator-online | 8.38 ms | 8.31 ms | 8.41 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party | 18.5 ms | 18.4 ms | 18.6 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-keygen | 22.7 ms | 22.6 ms | 22.8 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-mean | 18.5 ms | 18.4 ms | 18.5 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-mean-keygen | 22.1 ms | 22 ms | 22.1 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-mean-offline | 6.98 ms | 6.98 ms | 6.98 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-mean-online | 11.5 ms | 11.4 ms | 11.6 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-offline | 6.99 ms | 6.99 ms | 7 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set65-k28-option-small-session"></a>cpu-party-online | 11.5 ms | 11.4 ms | 11.6 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set65-k28-option-small-session"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set65-k28-option-small-session"></a>in-bytes-later | 61.8 kB | 61.2 kB | 62.3 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set65-k28-option-small-session"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set65-k28-option-small-session"></a>in-bytes-online | 61.7 kB | 61.1 kB | 62.2 kB | mean | 900 |
| <a id="rounds-keygen-t3-n5-f2-set65-k28-option-small-session"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set65-k28-option-small-session"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set65-k28-option-small-session"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set65-k28-option-small-session"></a>rounds-online | 2.41 | 2.38 | 2.44 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set65-k28-option-small-session"></a>rounds-online-p90 | 5 | 2 | 11 | p90 | 900 |
| <a id="store-t3-n5-f2-set65-k28-option-small-session"></a>store | 107 kB | 107 kB | 107 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set65-k28-option-small-session"></a>store-pool | 317 kB | 317 kB | 317 kB | mean | 1 |
| <a id="wall-t3-n5-f2-set65-k28-option-small-session"></a>wall | 27.4 ms | 27.3 ms | 27.5 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set65-k28-option-small-session"></a>wall-first | 24.7 ms | 24.5 ms | 36.4 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set65-k28-option-small-session"></a>wall-keygen | 34.7 ms | 34.6 ms | 34.8 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set65-k28-option-small-session"></a>wall-offline | 7.28 ms | 7.28 ms | 7.29 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set65-k28-option-small-session"></a>wall-online | 20.1 ms | 20 ms | 20.2 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set65-k28-option-small-session"></a>wall-online-p90 | 40.4 ms | 16.8 ms | 88.4 ms | p90 | 900 |

<a id="t3-n5-f2-set65-option-local-signer-first"></a>

## t = 3, n = 5, f = 2, set = 65, option = local signer first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set65-option-local-signer-first"></a>accept | 0.0858 | 0.0834 | 0.0883 | mean | 67725 |
| <a id="bytes-first-t3-n5-f2-set65-option-local-signer-first"></a>bytes-first | 199 kB | 192 kB | 207 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set65-option-local-signer-first"></a>bytes-keygen | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set65-option-local-signer-first"></a>bytes-later | 199 kB | 198 kB | 200 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set65-option-local-signer-first"></a>bytes-offline | 144 kB | 144 kB | 144 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set65-option-local-signer-first"></a>bytes-online | 54.4 kB | 53.7 kB | 55.9 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set65-option-local-signer-first"></a>bytes-online-on-turn | 59.8 kB | 58.9 kB | 61.2 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set65-option-local-signer-first"></a>coordinator-bytes-keygen | 941 kB | 941 kB | 941 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set65-option-local-signer-first"></a>coordinator-bytes-later | 290 kB | 289 kB | 292 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set65-option-local-signer-first"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set65-option-local-signer-first"></a>coordinator-bytes-online | 290 kB | 289 kB | 292 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set65-option-local-signer-first"></a>cpu-coordinator | 46.9 ms | 46.6 ms | 46.9 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set65-option-local-signer-first"></a>cpu-coordinator-keygen | 10 ms | 10 ms | 10.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set65-option-local-signer-first"></a>cpu-coordinator-offline | 19.6 ms | 19.6 ms | 19.7 ms | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set65-option-local-signer-first"></a>cpu-coordinator-online | 27.3 ms | 27 ms | 27.3 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party | 40.1 ms | 40.1 ms | 40.4 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-keygen | 22.5 ms | 22.4 ms | 22.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-mean | 40.1 ms | 40.1 ms | 40.3 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-mean-keygen | 22.3 ms | 21.9 ms | 22.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-mean-offline | 18.7 ms | 18.7 ms | 18.7 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-mean-online | 21.4 ms | 21.4 ms | 21.6 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-offline | 18.7 ms | 18.7 ms | 18.7 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set65-option-local-signer-first"></a>cpu-party-online | 21.4 ms | 21.4 ms | 21.7 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set65-option-local-signer-first"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set65-option-local-signer-first"></a>in-bytes-later | 145 kB | 145 kB | 146 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set65-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set65-option-local-signer-first"></a>in-bytes-online | 145 kB | 144 kB | 146 kB | mean | 900 |
| <a id="rounds-keygen-t3-n5-f2-set65-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set65-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set65-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set65-option-local-signer-first"></a>rounds-online | 2.01 | 2 | 2.03 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set65-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t3-n5-f2-set65-option-local-signer-first"></a>store | 107 kB | 107 kB | 107 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set65-option-local-signer-first"></a>store-pool | 850 kB | 850 kB | 850 kB | mean | 1 |
| <a id="wall-t3-n5-f2-set65-option-local-signer-first"></a>wall | 87.2 ms | 87 ms | 87.4 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set65-option-local-signer-first"></a>wall-first | 88.1 ms | 87 ms | 88.2 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set65-option-local-signer-first"></a>wall-keygen | 34.6 ms | 34.4 ms | 35.1 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set65-option-local-signer-first"></a>wall-offline | 38.3 ms | 38.3 ms | 38.4 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set65-option-local-signer-first"></a>wall-online | 48.8 ms | 48.6 ms | 49.1 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set65-option-local-signer-first"></a>wall-online-p90 | 49.7 ms | 48.6 ms | 137 ms | p90 | 900 |

<a id="t3-n5-f2-set87-option-local-signer-first"></a>

## t = 3, n = 5, f = 2, set = 87, option = local signer first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set87-option-local-signer-first"></a>accept | 0.167 | 0.166 | 0.169 | mean | 31640 |
| <a id="bytes-first-t3-n5-f2-set87-option-local-signer-first"></a>bytes-first | 159 kB | 136 kB | 183 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set87-option-local-signer-first"></a>bytes-keygen | 58.9 kB | 58.9 kB | 58.9 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set87-option-local-signer-first"></a>bytes-later | 146 kB | 145 kB | 146 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set87-option-local-signer-first"></a>bytes-offline | 89.7 kB | 89.7 kB | 89.7 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set87-option-local-signer-first"></a>bytes-online | 55.9 kB | 55.3 kB | 56.4 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set87-option-local-signer-first"></a>bytes-online-on-turn | 61.8 kB | 61.2 kB | 62.5 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set87-option-local-signer-first"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set87-option-local-signer-first"></a>coordinator-bytes-later | 181 kB | 180 kB | 182 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set87-option-local-signer-first"></a>coordinator-bytes-offline | 192 B | 192 B | 192 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set87-option-local-signer-first"></a>coordinator-bytes-online | 181 kB | 180 kB | 182 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set87-option-local-signer-first"></a>cpu-coordinator | 30.2 ms | 30.2 ms | 30.3 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set87-option-local-signer-first"></a>cpu-coordinator-keygen | 10.2 ms | 10.2 ms | 10.5 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set87-option-local-signer-first"></a>cpu-coordinator-offline | 12.6 ms | 12.6 ms | 12.6 ms | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set87-option-local-signer-first"></a>cpu-coordinator-online | 17.6 ms | 17.6 ms | 17.7 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party | 26.4 ms | 26.4 ms | 26.5 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-keygen | 24.6 ms | 24.5 ms | 25.3 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-mean | 26.4 ms | 26.3 ms | 26.4 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-mean-keygen | 24 ms | 23.9 ms | 24.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-mean-offline | 12 ms | 12 ms | 12 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-mean-online | 14.4 ms | 14.4 ms | 14.5 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-offline | 12 ms | 12 ms | 12 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set87-option-local-signer-first"></a>cpu-party-online | 14.4 ms | 14.4 ms | 14.5 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set87-option-local-signer-first"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set87-option-local-signer-first"></a>in-bytes-later | 90.6 kB | 90.2 kB | 91.1 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set87-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set87-option-local-signer-first"></a>in-bytes-online | 90.5 kB | 90.1 kB | 91 kB | mean | 900 |
| <a id="rounds-keygen-t3-n5-f2-set87-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set87-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set87-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set87-option-local-signer-first"></a>rounds-online | 2.01 | 2 | 2.03 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set87-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t3-n5-f2-set87-option-local-signer-first"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set87-option-local-signer-first"></a>store-pool | 540 kB | 540 kB | 540 kB | mean | 1 |
| <a id="wall-t3-n5-f2-set87-option-local-signer-first"></a>wall | 56.8 ms | 56.7 ms | 57 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set87-option-local-signer-first"></a>wall-first | 57.3 ms | 56 ms | 57.9 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set87-option-local-signer-first"></a>wall-keygen | 37.6 ms | 37.2 ms | 38.3 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set87-option-local-signer-first"></a>wall-offline | 24.5 ms | 24.5 ms | 24.6 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set87-option-local-signer-first"></a>wall-online | 32.2 ms | 32.2 ms | 32.4 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set87-option-local-signer-first"></a>wall-online-p90 | 33.4 ms | 32 ms | 87.8 ms | p90 | 900 |

<a id="t3-n5-f2-set65"></a>

## t = 3, n = 5, f = 2, set = 65

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set65"></a>accept | 0.0861 | 0.0845 | 0.0877 | mean | 67575 |
| <a id="bytes-first-t3-n5-f2-set65"></a>bytes-first | 278 kB | 266 kB | 288 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set65"></a>bytes-keygen | 50.1 kB | 50.1 kB | 50.1 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set65"></a>bytes-later | 267 kB | 266 kB | 268 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set65"></a>bytes-offline | 144 kB | 144 kB | 144 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set65"></a>bytes-online | 123 kB | 122 kB | 124 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set65"></a>bytes-online-on-turn | 135 kB | 135 kB | 136 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set65"></a>coordinator-bytes-keygen | 941 kB | 941 kB | 941 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set65"></a>coordinator-bytes-later | 434 kB | 434 kB | 435 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set65"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set65"></a>coordinator-bytes-online | 434 kB | 433 kB | 435 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set65"></a>cpu-coordinator | 21 ms | 21 ms | 21.2 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set65"></a>cpu-coordinator-keygen | 10.2 ms | 10.2 ms | 10.4 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set65"></a>cpu-coordinator-offline | 965 µs | 947 µs | 983 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set65"></a>cpu-coordinator-online | 20 ms | 20 ms | 20.2 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set65"></a>cpu-party | 43.7 ms | 43.6 ms | 43.7 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set65"></a>cpu-party-keygen | 23 ms | 22.7 ms | 23.2 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set65"></a>cpu-party-mean | 43.6 ms | 43.5 ms | 43.6 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set65"></a>cpu-party-mean-keygen | 22.4 ms | 22.2 ms | 22.6 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set65"></a>cpu-party-mean-offline | 18.7 ms | 18.7 ms | 18.7 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set65"></a>cpu-party-mean-online | 24.8 ms | 24.8 ms | 24.9 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set65"></a>cpu-party-offline | 18.8 ms | 18.8 ms | 18.8 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set65"></a>cpu-party-online | 24.8 ms | 24.8 ms | 24.9 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set65"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set65"></a>in-bytes-later | 145 kB | 145 kB | 145 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set65"></a>in-bytes-online | 145 kB | 144 kB | 145 kB | mean | 900 |
| <a id="pk-bytes-t3-n5-f2-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f2-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set65"></a>rounds-online | 2 | 2 | 2.01 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set65"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t3-n5-f2-set65"></a>store | 107 kB | 107 kB | 107 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set65"></a>store-pool | 850 kB | 850 kB | 850 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-set65"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="wall-t3-n5-f2-set65"></a>wall | 65 ms | 65 ms | 65.1 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set65"></a>wall-first | 65.4 ms | 65.2 ms | 66.8 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set65"></a>wall-keygen | 35 ms | 34.7 ms | 35.4 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set65"></a>wall-offline | 19.7 ms | 19.7 ms | 19.8 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set65"></a>wall-online | 45.3 ms | 45.2 ms | 45.4 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set65"></a>wall-online-p90 | 45.9 ms | 45.2 ms | 109 ms | p90 | 900 |

<a id="t3-n5-f2-set87"></a>

## t = 3, n = 5, f = 2, set = 87

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-set87"></a>accept | 0.166 | 0.164 | 0.168 | mean | 31500 |
| <a id="bytes-first-t3-n5-f2-set87"></a>bytes-first | 195 kB | 188 kB | 198 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-set87"></a>bytes-keygen | 58.9 kB | 58.9 kB | 58.9 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-set87"></a>bytes-later | 190 kB | 189 kB | 190 kB | mean | 900 |
| <a id="bytes-offline-t3-n5-f2-set87"></a>bytes-offline | 89.7 kB | 89.7 kB | 89.7 kB | mean | 900 |
| <a id="bytes-online-t3-n5-f2-set87"></a>bytes-online | 99.9 kB | 99.5 kB | 100 kB | mean | 900 |
| <a id="bytes-online-on-turn-t3-n5-f2-set87"></a>bytes-online-on-turn | 112 kB | 111 kB | 112 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-set87"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-set87"></a>coordinator-bytes-later | 271 kB | 271 kB | 271 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n5-f2-set87"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t3-n5-f2-set87"></a>coordinator-bytes-online | 270 kB | 270 kB | 270 kB | mean | 900 |
| <a id="cpu-coordinator-t3-n5-f2-set87"></a>cpu-coordinator | 13 ms | 13 ms | 13.1 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-set87"></a>cpu-coordinator-keygen | 10.3 ms | 10.2 ms | 10.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-set87"></a>cpu-coordinator-offline | 510 µs | 495 µs | 518 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n5-f2-set87"></a>cpu-coordinator-online | 12.5 ms | 12.5 ms | 12.6 ms | median | 900 |
| <a id="cpu-party-t3-n5-f2-set87"></a>cpu-party | 28.2 ms | 28.1 ms | 28.3 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n5-f2-set87"></a>cpu-party-keygen | 24.8 ms | 24.7 ms | 24.8 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-set87"></a>cpu-party-mean | 28.1 ms | 28.1 ms | 28.2 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-set87"></a>cpu-party-mean-keygen | 24 ms | 23.9 ms | 24.1 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-set87"></a>cpu-party-mean-offline | 12 ms | 12 ms | 12 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n5-f2-set87"></a>cpu-party-mean-online | 16.1 ms | 16.1 ms | 16.1 ms | median | 900 |
| <a id="cpu-party-offline-t3-n5-f2-set87"></a>cpu-party-offline | 12 ms | 12 ms | 12 ms | median | 900 |
| <a id="cpu-party-online-t3-n5-f2-set87"></a>cpu-party-online | 16.2 ms | 16.1 ms | 16.2 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n5-f2-set87"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-set87"></a>in-bytes-later | 90.2 kB | 90.2 kB | 90.2 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n5-f2-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t3-n5-f2-set87"></a>in-bytes-online | 90.1 kB | 90.1 kB | 90.1 kB | mean | 900 |
| <a id="pk-bytes-t3-n5-f2-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f2-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t3-n5-f2-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t3-n5-f2-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t3-n5-f2-set87"></a>rounds-online | 2 | 2 | 2 | mean | 900 |
| <a id="rounds-online-p90-t3-n5-f2-set87"></a>rounds-online-p90 | 2 | 2 | 2 | p90 | 900 |
| <a id="store-t3-n5-f2-set87"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-set87"></a>store-pool | 540 kB | 540 kB | 540 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-set87"></a>verify-time | 321 µs | 321 µs | 321 µs | median | 496 |
| <a id="wall-t3-n5-f2-set87"></a>wall | 41.6 ms | 41.5 ms | 41.7 ms | median | 900 |
| <a id="wall-first-t3-n5-f2-set87"></a>wall-first | 41.8 ms | 41.7 ms | 42 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f2-set87"></a>wall-keygen | 36.8 ms | 36.8 ms | 37 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-set87"></a>wall-offline | 12.6 ms | 12.5 ms | 12.6 ms | median | 900 |
| <a id="wall-online-t3-n5-f2-set87"></a>wall-online | 29 ms | 29 ms | 29.1 ms | median | 900 |
| <a id="wall-online-p90-t3-n5-f2-set87"></a>wall-online-p90 | 29.6 ms | 29.1 ms | 30.5 ms | p90 | 900 |

<a id="t4-n5-f3-set65-option-local-signer-first"></a>

## t = 4, n = 5, f = 3, set = 65, option = local signer first

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set65-option-local-signer-first"></a>accept | 0.0334 | 0.0333 | 0.0335 | mean | 192765 |
| <a id="bytes-first-t4-n5-f3-set65-option-local-signer-first"></a>bytes-first | 586 kB | 579 kB | 597 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set65-option-local-signer-first"></a>bytes-keygen | 40.9 kB | 40.9 kB | 40.9 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set65-option-local-signer-first"></a>bytes-later | 555 kB | 552 kB | 559 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set65-option-local-signer-first"></a>bytes-offline | 409 kB | 409 kB | 409 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set65-option-local-signer-first"></a>bytes-online | 146 kB | 143 kB | 149 kB | mean | 900 |
| <a id="bytes-online-on-turn-t4-n5-f3-set65-option-local-signer-first"></a>bytes-online-on-turn | 160 kB | 157 kB | 164 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set65-option-local-signer-first"></a>coordinator-bytes-keygen | 940 kB | 940 kB | 940 kB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set65-option-local-signer-first"></a>coordinator-bytes-later | 1.24 MB | 1.23 MB | 1.24 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set65-option-local-signer-first"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set65-option-local-signer-first"></a>coordinator-bytes-online | 1.24 MB | 1.23 MB | 1.24 MB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set65-option-local-signer-first"></a>cpu-coordinator | 144 ms | 143 ms | 144 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set65-option-local-signer-first"></a>cpu-coordinator-keygen | 9.82 ms | 9.82 ms | 9.87 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set65-option-local-signer-first"></a>cpu-coordinator-offline | 57.3 ms | 57.2 ms | 57.4 ms | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set65-option-local-signer-first"></a>cpu-coordinator-online | 86.5 ms | 85.9 ms | 86.8 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party | 119 ms | 119 ms | 120 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-keygen | 20 ms | 19.9 ms | 20.2 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-mean | 119 ms | 119 ms | 120 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-mean-keygen | 19.6 ms | 19.6 ms | 19.8 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-mean-offline | 54 ms | 53.9 ms | 54 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-mean-online | 65.4 ms | 64.9 ms | 65.7 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-offline | 54 ms | 53.9 ms | 54 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set65-option-local-signer-first"></a>cpu-party-online | 65.5 ms | 65 ms | 65.7 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set65-option-local-signer-first"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set65-option-local-signer-first"></a>in-bytes-later | 412 kB | 410 kB | 414 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set65-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set65-option-local-signer-first"></a>in-bytes-online | 412 kB | 410 kB | 414 kB | mean | 900 |
| <a id="rounds-keygen-t4-n5-f3-set65-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set65-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set65-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set65-option-local-signer-first"></a>rounds-online | 2.02 | 2 | 2.03 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set65-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t4-n5-f3-set65-option-local-signer-first"></a>store | 106 kB | 106 kB | 106 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set65-option-local-signer-first"></a>store-pool | 2.41 MB | 2.41 MB | 2.41 MB | mean | 1 |
| <a id="wall-t4-n5-f3-set65-option-local-signer-first"></a>wall | 264 ms | 263 ms | 265 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set65-option-local-signer-first"></a>wall-first | 266 ms | 266 ms | 266 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set65-option-local-signer-first"></a>wall-keygen | 31.5 ms | 31.5 ms | 31.8 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set65-option-local-signer-first"></a>wall-offline | 111 ms | 111 ms | 111 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set65-option-local-signer-first"></a>wall-online | 153 ms | 151 ms | 153 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set65-option-local-signer-first"></a>wall-online-p90 | 154 ms | 151 ms | 414 ms | p90 | 900 |

<a id="t4-n5-f3-set87-option-local-signer-first"></a>

## t = 4, n = 5, f = 3, set = 87, option = local signer first

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set87-option-local-signer-first"></a>accept | 0.0858 | 0.0841 | 0.0875 | mean | 68704 |
| <a id="bytes-first-t4-n5-f3-set87-option-local-signer-first"></a>bytes-first | 341 kB | 318 kB | 360 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set87-option-local-signer-first"></a>bytes-keygen | 46.8 kB | 46.8 kB | 46.8 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set87-option-local-signer-first"></a>bytes-later | 312 kB | 310 kB | 315 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set87-option-local-signer-first"></a>bytes-offline | 195 kB | 195 kB | 195 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set87-option-local-signer-first"></a>bytes-online | 117 kB | 116 kB | 120 kB | mean | 900 |
| <a id="bytes-online-on-turn-t4-n5-f3-set87-option-local-signer-first"></a>bytes-online-on-turn | 130 kB | 129 kB | 132 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set87-option-local-signer-first"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set87-option-local-signer-first"></a>coordinator-bytes-later | 588 kB | 586 kB | 592 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set87-option-local-signer-first"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set87-option-local-signer-first"></a>coordinator-bytes-online | 588 kB | 585 kB | 591 kB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set87-option-local-signer-first"></a>cpu-coordinator | 70.5 ms | 70.3 ms | 70.5 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set87-option-local-signer-first"></a>cpu-coordinator-keygen | 11.1 ms | 11 ms | 11.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set87-option-local-signer-first"></a>cpu-coordinator-offline | 27.7 ms | 27.7 ms | 27.7 ms | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set87-option-local-signer-first"></a>cpu-coordinator-online | 42.7 ms | 42.6 ms | 42.8 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party | 59.8 ms | 59.7 ms | 59.9 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-keygen | 23.3 ms | 23.1 ms | 23.4 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-mean | 59.7 ms | 59.6 ms | 59.8 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-mean-keygen | 22.7 ms | 22.5 ms | 22.8 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-mean-offline | 26.1 ms | 26 ms | 26.1 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-mean-online | 33.6 ms | 33.5 ms | 33.8 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-offline | 26.1 ms | 26 ms | 26.1 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set87-option-local-signer-first"></a>cpu-party-online | 33.7 ms | 33.6 ms | 33.9 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set87-option-local-signer-first"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set87-option-local-signer-first"></a>in-bytes-later | 196 kB | 195 kB | 197 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set87-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set87-option-local-signer-first"></a>in-bytes-online | 196 kB | 195 kB | 197 kB | mean | 900 |
| <a id="rounds-keygen-t4-n5-f3-set87-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set87-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set87-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set87-option-local-signer-first"></a>rounds-online | 2.01 | 2 | 2.03 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set87-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t4-n5-f3-set87-option-local-signer-first"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set87-option-local-signer-first"></a>store-pool | 1.17 MB | 1.17 MB | 1.17 MB | mean | 1 |
| <a id="wall-t4-n5-f3-set87-option-local-signer-first"></a>wall | 131 ms | 131 ms | 131 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set87-option-local-signer-first"></a>wall-first | 133 ms | 132 ms | 133 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set87-option-local-signer-first"></a>wall-keygen | 36 ms | 35.8 ms | 36.1 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set87-option-local-signer-first"></a>wall-offline | 53.9 ms | 53.7 ms | 53.9 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set87-option-local-signer-first"></a>wall-online | 77 ms | 76.7 ms | 77.2 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set87-option-local-signer-first"></a>wall-online-p90 | 78.9 ms | 76.3 ms | 206 ms | p90 | 900 |

<a id="t4-n5-f3-set65"></a>

## t = 4, n = 5, f = 3, set = 65

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set65"></a>accept | 0.0338 | 0.0335 | 0.0342 | mean | 192765 |
| <a id="bytes-first-t4-n5-f3-set65"></a>bytes-first | 778 kB | 774 kB | 781 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set65"></a>bytes-keygen | 40.9 kB | 40.9 kB | 40.9 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set65"></a>bytes-later | 749 kB | 747 kB | 750 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set65"></a>bytes-offline | 409 kB | 409 kB | 409 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set65"></a>bytes-online | 340 kB | 338 kB | 341 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set65"></a>coordinator-bytes-keygen | 940 kB | 940 kB | 940 kB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set65"></a>coordinator-bytes-later | 1.65 MB | 1.64 MB | 1.65 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set65"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set65"></a>coordinator-bytes-online | 1.65 MB | 1.64 MB | 1.65 MB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set65"></a>cpu-coordinator | 65.6 ms | 65.5 ms | 65.8 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set65"></a>cpu-coordinator-keygen | 9.82 ms | 9.79 ms | 10 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set65"></a>cpu-coordinator-offline | 3.45 ms | 3.44 ms | 3.51 ms | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set65"></a>cpu-coordinator-online | 62.1 ms | 62 ms | 62.4 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set65"></a>cpu-party | 130 ms | 130 ms | 130 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set65"></a>cpu-party-keygen | 20.8 ms | 20.2 ms | 21 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set65"></a>cpu-party-mean | 130 ms | 130 ms | 130 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set65"></a>cpu-party-mean-keygen | 20 ms | 19.6 ms | 20.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set65"></a>cpu-party-mean-offline | 53.4 ms | 53.4 ms | 53.4 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set65"></a>cpu-party-mean-online | 76.2 ms | 76.2 ms | 76.7 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set65"></a>cpu-party-offline | 53.6 ms | 53.5 ms | 53.7 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set65"></a>cpu-party-online | 76.3 ms | 76.3 ms | 76.7 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set65"></a>in-bytes-keygen | 191 kB | 191 kB | 191 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set65"></a>in-bytes-later | 412 kB | 411 kB | 414 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set65"></a>in-bytes-online | 412 kB | 411 kB | 414 kB | mean | 900 |
| <a id="pk-bytes-t4-n5-f3-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t4-n5-f3-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set65"></a>rounds-online | 2.02 | 2.01 | 2.03 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set65"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t4-n5-f3-set65"></a>store | 106 kB | 106 kB | 106 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set65"></a>store-pool | 2.41 MB | 2.41 MB | 2.41 MB | mean | 1 |
| <a id="verify-bytes-t4-n5-f3-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t4-n5-f3-set65"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t4-n5-f3-set65"></a>wall | 197 ms | 196 ms | 197 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set65"></a>wall-first | 199 ms | 198 ms | 201 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set65"></a>wall-keygen | 32.5 ms | 31.6 ms | 32.6 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set65"></a>wall-offline | 57 ms | 57 ms | 57.1 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set65"></a>wall-online | 139 ms | 139 ms | 140 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set65"></a>wall-online-p90 | 140 ms | 139 ms | 337 ms | p90 | 900 |

<a id="t4-n5-f3-set87"></a>

## t = 4, n = 5, f = 3, set = 87

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n5-f3-set87"></a>accept | 0.0855 | 0.084 | 0.0885 | mean | 68704 |
| <a id="bytes-first-t4-n5-f3-set87"></a>bytes-first | 432 kB | 421 kB | 447 kB | mean | 3 |
| <a id="bytes-keygen-t4-n5-f3-set87"></a>bytes-keygen | 46.8 kB | 46.8 kB | 46.8 kB | mean | 3 |
| <a id="bytes-later-t4-n5-f3-set87"></a>bytes-later | 409 kB | 407 kB | 411 kB | mean | 900 |
| <a id="bytes-offline-t4-n5-f3-set87"></a>bytes-offline | 195 kB | 195 kB | 195 kB | mean | 900 |
| <a id="bytes-online-t4-n5-f3-set87"></a>bytes-online | 215 kB | 212 kB | 216 kB | mean | 900 |
| <a id="bytes-online-on-turn-t4-n5-f3-set87"></a>bytes-online-on-turn | 236 kB | 236 kB | 237 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t4-n5-f3-set87"></a>coordinator-bytes-keygen | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="coordinator-bytes-later-t4-n5-f3-set87"></a>coordinator-bytes-later | 784 kB | 781 kB | 786 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t4-n5-f3-set87"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t4-n5-f3-set87"></a>coordinator-bytes-online | 784 kB | 781 kB | 786 kB | mean | 900 |
| <a id="cpu-coordinator-t4-n5-f3-set87"></a>cpu-coordinator | 30.3 ms | 30.1 ms | 30.3 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t4-n5-f3-set87"></a>cpu-coordinator-keygen | 11.1 ms | 11.1 ms | 11.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t4-n5-f3-set87"></a>cpu-coordinator-offline | 1.55 ms | 1.54 ms | 1.56 ms | median | 900 |
| <a id="cpu-coordinator-online-t4-n5-f3-set87"></a>cpu-coordinator-online | 28.7 ms | 28.5 ms | 28.7 ms | median | 900 |
| <a id="cpu-party-t4-n5-f3-set87"></a>cpu-party | 65 ms | 64.8 ms | 65.2 ms | median | 900 |
| <a id="cpu-party-keygen-t4-n5-f3-set87"></a>cpu-party-keygen | 23.5 ms | 23.5 ms | 23.6 ms | median | 3 |
| <a id="cpu-party-mean-t4-n5-f3-set87"></a>cpu-party-mean | 65 ms | 64.7 ms | 65.1 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t4-n5-f3-set87"></a>cpu-party-mean-keygen | 22.9 ms | 22.7 ms | 23 ms | median | 3 |
| <a id="cpu-party-mean-offline-t4-n5-f3-set87"></a>cpu-party-mean-offline | 26 ms | 26 ms | 26.1 ms | median | 900 |
| <a id="cpu-party-mean-online-t4-n5-f3-set87"></a>cpu-party-mean-online | 39 ms | 38.7 ms | 39 ms | median | 900 |
| <a id="cpu-party-offline-t4-n5-f3-set87"></a>cpu-party-offline | 26.1 ms | 26.1 ms | 26.2 ms | median | 900 |
| <a id="cpu-party-online-t4-n5-f3-set87"></a>cpu-party-online | 39 ms | 38.8 ms | 39 ms | median | 900 |
| <a id="in-bytes-keygen-t4-n5-f3-set87"></a>in-bytes-keygen | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="in-bytes-later-t4-n5-f3-set87"></a>in-bytes-later | 196 kB | 195 kB | 197 kB | mean | 900 |
| <a id="in-bytes-offline-t4-n5-f3-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t4-n5-f3-set87"></a>in-bytes-online | 196 kB | 195 kB | 196 kB | mean | 900 |
| <a id="pk-bytes-t4-n5-f3-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t4-n5-f3-set87"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t4-n5-f3-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t4-n5-f3-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t4-n5-f3-set87"></a>rounds-online | 2.01 | 2 | 2.02 | mean | 900 |
| <a id="rounds-online-p90-t4-n5-f3-set87"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t4-n5-f3-set87"></a>store | 121 kB | 121 kB | 121 kB | mean | 3 |
| <a id="store-pool-t4-n5-f3-set87"></a>store-pool | 1.17 MB | 1.17 MB | 1.17 MB | mean | 1 |
| <a id="verify-bytes-t4-n5-f3-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t4-n5-f3-set87"></a>verify-time | 320 µs | 320 µs | 322 µs | median | 496 |
| <a id="wall-t4-n5-f3-set87"></a>wall | 96.3 ms | 95.9 ms | 96.4 ms | median | 900 |
| <a id="wall-first-t4-n5-f3-set87"></a>wall-first | 96 ms | 95.6 ms | 96.8 ms | median | 3 |
| <a id="wall-keygen-t4-n5-f3-set87"></a>wall-keygen | 36.4 ms | 36.2 ms | 36.6 ms | median | 3 |
| <a id="wall-offline-t4-n5-f3-set87"></a>wall-offline | 27.6 ms | 27.6 ms | 27.7 ms | median | 900 |
| <a id="wall-online-t4-n5-f3-set87"></a>wall-online | 68.7 ms | 68.3 ms | 68.7 ms | median | 900 |
| <a id="wall-online-p90-t4-n5-f3-set87"></a>wall-online-p90 | 69 ms | 68 ms | 163 ms | p90 | 900 |

<a id="t5-n5-f4-set65-option-local-signer-first"></a>

## t = 5, n = 5, f = 4, set = 65, option = local signer first

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set65-option-local-signer-first"></a>accept | 0.0293 | 0.0287 | 0.0298 | mean | 219600 |
| <a id="bytes-first-t5-n5-f4-set65-option-local-signer-first"></a>bytes-first | 691 kB | 682 kB | 701 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set65-option-local-signer-first"></a>bytes-keygen | 27.5 kB | 27.5 kB | 27.5 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set65-option-local-signer-first"></a>bytes-later | 689 kB | 688 kB | 691 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set65-option-local-signer-first"></a>bytes-offline | 469 kB | 469 kB | 469 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set65-option-local-signer-first"></a>bytes-online | 220 kB | 219 kB | 222 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set65-option-local-signer-first"></a>coordinator-bytes-keygen | 717 kB | 717 kB | 717 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set65-option-local-signer-first"></a>coordinator-bytes-later | 1.88 MB | 1.88 MB | 1.88 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set65-option-local-signer-first"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set65-option-local-signer-first"></a>coordinator-bytes-online | 1.88 MB | 1.88 MB | 1.88 MB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set65-option-local-signer-first"></a>cpu-coordinator | 177 ms | 177 ms | 177 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set65-option-local-signer-first"></a>cpu-coordinator-keygen | 10.4 ms | 10.3 ms | 10.5 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set65-option-local-signer-first"></a>cpu-coordinator-offline | 66.5 ms | 66.4 ms | 66.5 ms | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set65-option-local-signer-first"></a>cpu-coordinator-online | 111 ms | 110 ms | 111 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party | 143 ms | 143 ms | 143 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-keygen | 17.6 ms | 17.6 ms | 17.7 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-mean | 142 ms | 142 ms | 143 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-mean-keygen | 17.1 ms | 17 ms | 17.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-mean-offline | 61.3 ms | 61.3 ms | 61.4 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-mean-online | 81.1 ms | 81 ms | 81.2 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-offline | 61.4 ms | 61.4 ms | 61.6 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set65-option-local-signer-first"></a>cpu-party-online | 81.3 ms | 81.2 ms | 81.6 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set65-option-local-signer-first"></a>in-bytes-keygen | 146 kB | 146 kB | 146 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set65-option-local-signer-first"></a>in-bytes-later | 469 kB | 469 kB | 469 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set65-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set65-option-local-signer-first"></a>in-bytes-online | 469 kB | 469 kB | 469 kB | mean | 900 |
| <a id="rounds-keygen-t5-n5-f4-set65-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set65-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set65-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set65-option-local-signer-first"></a>rounds-online | 2 | 2 | 2 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set65-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 2 | p90 | 900 |
| <a id="store-t5-n5-f4-set65-option-local-signer-first"></a>store | 83.8 kB | 83.8 kB | 83.8 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set65-option-local-signer-first"></a>store-pool | 2.76 MB | 2.76 MB | 2.76 MB | mean | 1 |
| <a id="wall-t5-n5-f4-set65-option-local-signer-first"></a>wall | 321 ms | 321 ms | 322 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set65-option-local-signer-first"></a>wall-first | 319 ms | 318 ms | 320 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set65-option-local-signer-first"></a>wall-keygen | 29.7 ms | 29.3 ms | 29.8 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set65-option-local-signer-first"></a>wall-offline | 128 ms | 128 ms | 129 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set65-option-local-signer-first"></a>wall-online | 193 ms | 193 ms | 194 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set65-option-local-signer-first"></a>wall-online-p90 | 197 ms | 193 ms | 327 ms | p90 | 900 |

<a id="t5-n5-f4-set87-option-local-signer-first"></a>

## t = 5, n = 5, f = 4, set = 87, option = local signer first

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set87-option-local-signer-first"></a>accept | 0.0769 | 0.0764 | 0.0779 | mean | 77658 |
| <a id="bytes-first-t5-n5-f4-set87-option-local-signer-first"></a>bytes-first | 389 kB | 385 kB | 396 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set87-option-local-signer-first"></a>bytes-keygen | 28.9 kB | 28.9 kB | 28.9 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set87-option-local-signer-first"></a>bytes-later | 382 kB | 381 kB | 382 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set87-option-local-signer-first"></a>bytes-offline | 220 kB | 220 kB | 220 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set87-option-local-signer-first"></a>bytes-online | 161 kB | 161 kB | 162 kB | mean | 900 |
| <a id="bytes-online-on-turn-t5-n5-f4-set87-option-local-signer-first"></a>bytes-online-on-turn | 179 kB | 178 kB | 179 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set87-option-local-signer-first"></a>coordinator-bytes-keygen | 790 kB | 790 kB | 790 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set87-option-local-signer-first"></a>coordinator-bytes-later | 887 kB | 884 kB | 890 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set87-option-local-signer-first"></a>coordinator-bytes-offline | 384 B | 384 B | 384 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set87-option-local-signer-first"></a>coordinator-bytes-online | 886 kB | 883 kB | 889 kB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set87-option-local-signer-first"></a>cpu-coordinator | 86.5 ms | 86.2 ms | 86.6 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set87-option-local-signer-first"></a>cpu-coordinator-keygen | 10.2 ms | 10.2 ms | 10.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set87-option-local-signer-first"></a>cpu-coordinator-offline | 31.9 ms | 31.8 ms | 31.9 ms | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set87-option-local-signer-first"></a>cpu-coordinator-online | 54.6 ms | 54.4 ms | 54.7 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party | 71.8 ms | 71.6 ms | 71.9 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-keygen | 18.2 ms | 18.2 ms | 18.3 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-mean | 71.6 ms | 71.4 ms | 71.8 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-mean-keygen | 17.5 ms | 17.5 ms | 17.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-mean-offline | 29.5 ms | 29.5 ms | 29.5 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-mean-online | 42.1 ms | 42 ms | 42.3 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-offline | 29.6 ms | 29.5 ms | 29.6 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set87-option-local-signer-first"></a>cpu-party-online | 42.2 ms | 42.1 ms | 42.3 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set87-option-local-signer-first"></a>in-bytes-keygen | 161 kB | 161 kB | 161 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set87-option-local-signer-first"></a>in-bytes-later | 222 kB | 221 kB | 222 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set87-option-local-signer-first"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set87-option-local-signer-first"></a>in-bytes-online | 222 kB | 221 kB | 222 kB | mean | 900 |
| <a id="rounds-keygen-t5-n5-f4-set87-option-local-signer-first"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set87-option-local-signer-first"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set87-option-local-signer-first"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set87-option-local-signer-first"></a>rounds-online | 2.01 | 2 | 2.02 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set87-option-local-signer-first"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t5-n5-f4-set87-option-local-signer-first"></a>store | 91.1 kB | 91.1 kB | 91.1 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set87-option-local-signer-first"></a>store-pool | 1.33 MB | 1.33 MB | 1.33 MB | mean | 1 |
| <a id="wall-t5-n5-f4-set87-option-local-signer-first"></a>wall | 160 ms | 159 ms | 160 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set87-option-local-signer-first"></a>wall-first | 158 ms | 157 ms | 158 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set87-option-local-signer-first"></a>wall-keygen | 29.6 ms | 29.6 ms | 29.9 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set87-option-local-signer-first"></a>wall-offline | 61.8 ms | 61.6 ms | 61.8 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set87-option-local-signer-first"></a>wall-online | 97.9 ms | 97.5 ms | 98.2 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set87-option-local-signer-first"></a>wall-online-p90 | 101 ms | 97.1 ms | 255 ms | p90 | 900 |

<a id="t5-n5-f4-set65"></a>

## t = 5, n = 5, f = 4, set = 65

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set65"></a>accept | 0.0291 | 0.0285 | 0.0295 | mean | 219844 |
| <a id="bytes-first-t5-n5-f4-set65"></a>bytes-first | 961 kB | 940 kB | 980 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set65"></a>bytes-keygen | 27.5 kB | 27.5 kB | 27.5 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set65"></a>bytes-later | 914 kB | 913 kB | 916 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set65"></a>bytes-offline | 469 kB | 469 kB | 469 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set65"></a>bytes-online | 446 kB | 444 kB | 448 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set65"></a>coordinator-bytes-keygen | 717 kB | 717 kB | 717 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set65"></a>coordinator-bytes-later | 2.35 MB | 2.35 MB | 2.35 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set65"></a>coordinator-bytes-offline | 480 B | 480 B | 480 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set65"></a>coordinator-bytes-online | 2.35 MB | 2.35 MB | 2.35 MB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set65"></a>cpu-coordinator | 77.6 ms | 77.4 ms | 77.7 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set65"></a>cpu-coordinator-keygen | 10.4 ms | 10.3 ms | 10.5 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set65"></a>cpu-coordinator-offline | 4.86 ms | 4.85 ms | 4.87 ms | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set65"></a>cpu-coordinator-online | 72.8 ms | 72.5 ms | 72.8 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set65"></a>cpu-party | 158 ms | 158 ms | 158 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set65"></a>cpu-party-keygen | 17.9 ms | 17.5 ms | 18.3 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set65"></a>cpu-party-mean | 157 ms | 157 ms | 158 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set65"></a>cpu-party-mean-keygen | 17.1 ms | 16.9 ms | 17.6 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set65"></a>cpu-party-mean-offline | 61 ms | 61 ms | 61 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set65"></a>cpu-party-mean-online | 96.5 ms | 96.5 ms | 96.7 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set65"></a>cpu-party-offline | 61.3 ms | 61.2 ms | 61.3 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set65"></a>cpu-party-online | 96.8 ms | 96.8 ms | 97 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set65"></a>in-bytes-keygen | 146 kB | 146 kB | 146 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set65"></a>in-bytes-later | 470 kB | 469 kB | 471 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set65"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set65"></a>in-bytes-online | 470 kB | 469 kB | 471 kB | mean | 900 |
| <a id="pk-bytes-t5-n5-f4-set65"></a>pk-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="rounds-keygen-t5-n5-f4-set65"></a>rounds-keygen | 6 | 6 | 6 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set65"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set65"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set65"></a>rounds-online | 2 | 2 | 2.01 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set65"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t5-n5-f4-set65"></a>store | 83.8 kB | 83.8 kB | 83.8 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set65"></a>store-pool | 2.76 MB | 2.76 MB | 2.76 MB | mean | 1 |
| <a id="verify-bytes-t5-n5-f4-set65"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f4-set65"></a>verify-time | 204 µs | 203 µs | 204 µs | median | 992 |
| <a id="wall-t5-n5-f4-set65"></a>wall | 238 ms | 238 ms | 238 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set65"></a>wall-first | 243 ms | 240 ms | 246 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set65"></a>wall-keygen | 29.1 ms | 28.9 ms | 30 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set65"></a>wall-offline | 66.4 ms | 66.4 ms | 66.5 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set65"></a>wall-online | 171 ms | 171 ms | 172 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set65"></a>wall-online-p90 | 173 ms | 171 ms | 406 ms | p90 | 900 |

<a id="t5-n5-f4-set87"></a>

## t = 5, n = 5, f = 4, set = 87

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f4-set87"></a>accept | 0.0782 | 0.0765 | 0.081 | mean | 77658 |
| <a id="bytes-first-t5-n5-f4-set87"></a>bytes-first | 526 kB | 509 kB | 540 kB | mean | 3 |
| <a id="bytes-keygen-t5-n5-f4-set87"></a>bytes-keygen | 37 kB | 28.9 kB | 53.2 kB | mean | 3 |
| <a id="bytes-later-t5-n5-f4-set87"></a>bytes-later | 489 kB | 488 kB | 489 kB | mean | 900 |
| <a id="bytes-offline-t5-n5-f4-set87"></a>bytes-offline | 220 kB | 220 kB | 220 kB | mean | 900 |
| <a id="bytes-online-t5-n5-f4-set87"></a>bytes-online | 269 kB | 268 kB | 269 kB | mean | 900 |
| <a id="bytes-online-on-turn-t5-n5-f4-set87"></a>bytes-online-on-turn | 295 kB | 294 kB | 296 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t5-n5-f4-set87"></a>coordinator-bytes-keygen | 902 kB | 790 kB | 1.13 MB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n5-f4-set87"></a>coordinator-bytes-later | 1.11 MB | 1.11 MB | 1.11 MB | mean | 900 |
| <a id="coordinator-bytes-offline-t5-n5-f4-set87"></a>coordinator-bytes-offline | 480 B | 480 B | 480 B | mean | 900 |
| <a id="coordinator-bytes-online-t5-n5-f4-set87"></a>coordinator-bytes-online | 1.11 MB | 1.11 MB | 1.11 MB | mean | 900 |
| <a id="cpu-coordinator-t5-n5-f4-set87"></a>cpu-coordinator | 36 ms | 36 ms | 36 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t5-n5-f4-set87"></a>cpu-coordinator-keygen | 10.3 ms | 10.3 ms | 11.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n5-f4-set87"></a>cpu-coordinator-offline | 2.23 ms | 2.22 ms | 2.23 ms | median | 900 |
| <a id="cpu-coordinator-online-t5-n5-f4-set87"></a>cpu-coordinator-online | 33.8 ms | 33.8 ms | 33.8 ms | median | 900 |
| <a id="cpu-party-t5-n5-f4-set87"></a>cpu-party | 78.7 ms | 78.7 ms | 78.7 ms | median | 900 |
| <a id="cpu-party-keygen-t5-n5-f4-set87"></a>cpu-party-keygen | 18.4 ms | 18 ms | 21.7 ms | median | 3 |
| <a id="cpu-party-mean-t5-n5-f4-set87"></a>cpu-party-mean | 78.4 ms | 78.4 ms | 78.5 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t5-n5-f4-set87"></a>cpu-party-mean-keygen | 17.6 ms | 17.4 ms | 21.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n5-f4-set87"></a>cpu-party-mean-offline | 29.5 ms | 29.5 ms | 29.6 ms | median | 900 |
| <a id="cpu-party-mean-online-t5-n5-f4-set87"></a>cpu-party-mean-online | 48.9 ms | 48.9 ms | 48.9 ms | median | 900 |
| <a id="cpu-party-offline-t5-n5-f4-set87"></a>cpu-party-offline | 29.7 ms | 29.7 ms | 29.7 ms | median | 900 |
| <a id="cpu-party-online-t5-n5-f4-set87"></a>cpu-party-online | 49.1 ms | 49 ms | 49.1 ms | median | 900 |
| <a id="in-bytes-keygen-t5-n5-f4-set87"></a>in-bytes-keygen | 185 kB | 161 kB | 231 kB | mean | 3 |
| <a id="in-bytes-later-t5-n5-f4-set87"></a>in-bytes-later | 222 kB | 222 kB | 222 kB | mean | 900 |
| <a id="in-bytes-offline-t5-n5-f4-set87"></a>in-bytes-offline | 96 B | 96 B | 96 B | mean | 900 |
| <a id="in-bytes-online-t5-n5-f4-set87"></a>in-bytes-online | 222 kB | 222 kB | 222 kB | mean | 900 |
| <a id="pk-bytes-t5-n5-f4-set87"></a>pk-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="rounds-keygen-t5-n5-f4-set87"></a>rounds-keygen | 7.67 | 6 | 11 | mean | 3 |
| <a id="rounds-offer-t5-n5-f4-set87"></a>rounds-offer | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t5-n5-f4-set87"></a>rounds-offline | 1 | 1 | 1 | mean | 900 |
| <a id="rounds-online-t5-n5-f4-set87"></a>rounds-online | 2.01 | 2.01 | 2.01 | mean | 900 |
| <a id="rounds-online-p90-t5-n5-f4-set87"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 900 |
| <a id="store-t5-n5-f4-set87"></a>store | 91.1 kB | 91.1 kB | 91.1 kB | mean | 3 |
| <a id="store-pool-t5-n5-f4-set87"></a>store-pool | 1.33 MB | 1.33 MB | 1.33 MB | mean | 1 |
| <a id="verify-bytes-t5-n5-f4-set87"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t5-n5-f4-set87"></a>verify-time | 321 µs | 321 µs | 322 µs | median | 496 |
| <a id="wall-t5-n5-f4-set87"></a>wall | 117 ms | 116 ms | 117 ms | median | 900 |
| <a id="wall-first-t5-n5-f4-set87"></a>wall-first | 116 ms | 115 ms | 116 ms | median | 3 |
| <a id="wall-keygen-t5-n5-f4-set87"></a>wall-keygen | 30.3 ms | 29.7 ms | 35 ms | median | 3 |
| <a id="wall-offline-t5-n5-f4-set87"></a>wall-offline | 32.1 ms | 32.1 ms | 32.2 ms | median | 900 |
| <a id="wall-online-t5-n5-f4-set87"></a>wall-online | 84.4 ms | 84.3 ms | 84.4 ms | median | 900 |
| <a id="wall-online-p90-t5-n5-f4-set87"></a>wall-online-p90 | 85.4 ms | 83.8 ms | 208 ms | p90 | 900 |
