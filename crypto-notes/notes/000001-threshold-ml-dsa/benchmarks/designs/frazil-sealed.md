# Measured costs: Frazil, sealed

The form that tolerates cloned processes and repeated draws within a budget. Batches, lists and first signatures run as in the rows of Frazil, on a sealed set-up. See the [page](../../ideas/test-hidden/frazil.md), [specification](../../specs/frazil.md), [frazil](../../code/frazil).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: all holders, or the signers that each batch names; *rounds*: the least rounds after the message; *width*: positions that one step names; *ahead*: positions whose masks ride on a release; *length*: positions of a list; *slots*: gates that one message carries, with all holders as preparers; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams.

Costs of this design: *store-pool*: the most that a holder has in memory after a batch, with each vector packed.

This page has parts: 1, [2](frazil-sealed-2.md).

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh frazil guards=all 3-of-3 5-of-5 9-of-9` | measured, 8 | `163f9d9e8d62` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil guards=all 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil guards=named 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh frazil guards=all circuits=short 3-of-4 7-of-10` | measured, 8 | `163f9d9e8d62` |

<a id="t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 280 kB | 264 kB | 528 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 164 ms | 164 ms | 165 ms | median | 16 |

<a id="t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 262 kB | 233 kB | 466 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 198 ms | 185 ms | 204 ms | median | 16 |

<a id="t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.56 | 0.544 | 0.576 | mean | 291 |
| <a id="attempts-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.79 | 1.73 | 1.84 | mean | 163 |
| <a id="attempts-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.79 | 1.73 | 1.84 | mean | 163 |
| <a id="bodies-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.29 | 3.22 | 3.38 | mean | 163 |
| <a id="bytes-attempt-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 68.2 kB | 68.2 kB | 68.2 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 93.8 kB | 93.8 kB | 93.8 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 128 kB | 126 kB | 130 kB | mean | 163 |
| <a id="bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 121 kB | 118 kB | 123 kB | mean | 163 |
| <a id="bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 7.33 kB | 7.16 kB | 7.5 kB | mean | 163 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 306 kB | 301 kB | 312 kB | mean | 163 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 306 kB | 300 kB | 311 kB | mean | 163 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 602 B | 600 B | 603 B | mean | 163 |
| <a id="cpu-coordinator-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 9.38 ms | 9.35 ms | 9.4 ms | median | 163 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.52 ms | 1.51 ms | 1.54 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 948 µs | 942 µs | 954 µs | median | 163 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.43 ms | 8.4 ms | 8.46 ms | median | 163 |
| <a id="cpu-party-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 61.5 ms | 61 ms | 62.1 ms | median | 163 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 16.4 ms | 16.4 ms | 16.4 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 61.2 ms | 60.7 ms | 61.8 ms | median | 163 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.2 ms | 16.2 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 53.2 ms | 52.7 ms | 53.7 ms | median | 163 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.01 ms | 7.91 ms | 8.1 ms | median | 163 |
| <a id="cpu-party-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 53.5 ms | 53.1 ms | 54 ms | median | 163 |
| <a id="cpu-party-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.01 ms | 7.92 ms | 8.11 ms | median | 163 |
| <a id="format-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.982 | 0.976 | 0.988 | mean | 166 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 102 kB | 100 kB | 104 kB | mean | 163 |
| <a id="in-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 102 kB | 100 kB | 104 kB | mean | 163 |
| <a id="in-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 201 B | 200 B | 201 B | mean | 163 |
| <a id="kits-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 163 |
| <a id="lists-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.01 | 1.02 | mean | 163 |
| <a id="rounds-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.12 | 2.1 | 2.14 | mean | 163 |
| <a id="rounds-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 163 |
| <a id="store-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 29.1 kB | 29.1 kB | 29.1 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 288 kB | 288 kB | 288 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.57 | 0.551 | 0.59 | mean | 291 |
| <a id="verify-bytes-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.8 µs | 99.7 µs | 99.9 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 71.4 ms | 70.9 ms | 72 ms | median | 163 |
| <a id="wall-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 18.1 ms | 18 ms | 18.1 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 55 ms | 54.5 ms | 55.5 ms | median | 163 |
| <a id="wall-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 16.4 ms | 16.4 ms | 16.5 ms | median | 163 |
| <a id="wall-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 20.5 ms | 14.7 ms | 60 ms | p90 | 163 |

<a id="t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.576 | 0.562 | 0.589 | mean | 290 |
| <a id="attempts-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.74 | 1.7 | 1.78 | mean | 167 |
| <a id="attempts-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.74 | 1.7 | 1.78 | mean | 167 |
| <a id="bodies-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.32 | 3.24 | 3.41 | mean | 167 |
| <a id="bytes-attempt-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 59.4 kB | 59.4 kB | 59.4 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 93.8 kB | 93.8 kB | 93.8 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 109 kB | 106 kB | 112 kB | mean | 167 |
| <a id="bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 102 kB | 99.4 kB | 106 kB | mean | 167 |
| <a id="bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.72 kB | 6.56 kB | 6.89 kB | mean | 167 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 298 kB | 290 kB | 307 kB | mean | 167 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 297 kB | 289 kB | 307 kB | mean | 167 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 698 B | 685 B | 712 B | mean | 167 |
| <a id="cpu-coordinator-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 16.3 ms | 16.1 ms | 16.5 ms | median | 167 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.63 ms | 1.57 ms | 1.69 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.03 ms | 1.03 ms | 1.04 ms | median | 167 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.3 ms | 15.1 ms | 15.5 ms | median | 167 |
| <a id="cpu-party-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 68 ms | 67.1 ms | 68.9 ms | median | 167 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 16.4 ms | 15.9 ms | 17 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 67.7 ms | 66.7 ms | 68.7 ms | median | 167 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.2 ms | 15.7 ms | 16.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 52.4 ms | 51.5 ms | 53.2 ms | median | 167 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.3 ms | 15.1 ms | 15.5 ms | median | 167 |
| <a id="cpu-party-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 52.7 ms | 52 ms | 53.5 ms | median | 167 |
| <a id="cpu-party-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.3 ms | 15.2 ms | 15.5 ms | median | 167 |
| <a id="format-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.971 | 0.953 | 0.989 | mean | 172 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 99.4 kB | 96.5 kB | 102 kB | mean | 167 |
| <a id="in-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 99.1 kB | 96.3 kB | 102 kB | mean | 167 |
| <a id="in-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 233 B | 228 B | 237 B | mean | 167 |
| <a id="kits-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.38 | 6.24 | 6.52 | mean | 167 |
| <a id="lists-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.01 | 1.05 | mean | 167 |
| <a id="rounds-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.17 | 3.1 | 3.23 | mean | 167 |
| <a id="rounds-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 167 |
| <a id="store-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 29.1 kB | 29.1 kB | 29.1 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 296 kB | 296 kB | 296 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.593 | 0.59 | 0.596 | mean | 290 |
| <a id="verify-bytes-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 85 ms | 83.9 ms | 86.1 ms | median | 167 |
| <a id="wall-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 18.3 ms | 17.7 ms | 18.9 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 54.4 ms | 53.6 ms | 55.2 ms | median | 167 |
| <a id="wall-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 30.6 ms | 30.3 ms | 31 ms | median | 167 |
| <a id="wall-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 30.3 ms | 28.8 ms | 85.7 ms | p90 | 167 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 162 kB | 162 kB | 162 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 42.9 ms | 42.5 ms | 46.1 ms | median | 16 |

<a id="t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 167 kB | 134 kB | 535 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 60.1 ms | 59.6 ms | 61.8 ms | median | 16 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 170 kB | 160 kB | 314 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 42.2 ms | 41.9 ms | 42.5 ms | median | 16 |

<a id="t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 151 kB | 134 kB | 272 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 60.7 ms | 56.9 ms | 62.8 ms | median | 16 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.56 | 0.559 | 0.561 | mean | 862 |
| <a id="attempts-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.78 | 1.78 | 1.79 | mean | 483 |
| <a id="attempts-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.78 | 1.78 | 1.79 | mean | 483 |
| <a id="bodies-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.3 | 3.29 | 3.31 | mean | 483 |
| <a id="bytes-attempt-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 37.6 kB | 37.6 kB | 37.6 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 74.6 kB | 74.2 kB | 75 kB | mean | 483 |
| <a id="bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 67.3 kB | 66.9 kB | 67.7 kB | mean | 483 |
| <a id="bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 7.33 kB | 7.31 kB | 7.36 kB | mean | 483 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 403 kB | 400 kB | 405 kB | mean | 483 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 402 kB | 399 kB | 404 kB | mean | 483 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 599 B | 595 B | 603 B | mean | 483 |
| <a id="cpu-coordinator-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 9.5 ms | 9.49 ms | 9.51 ms | median | 483 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.69 ms | 1.68 ms | 1.71 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.31 ms | 1.31 ms | 1.32 ms | median | 483 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.19 ms | 8.18 ms | 8.2 ms | median | 483 |
| <a id="cpu-party-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 16.3 ms | 16.2 ms | 16.4 ms | median | 483 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 9.68 ms | 9.66 ms | 9.69 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 14 ms | 14 ms | 14 ms | median | 483 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 9.45 ms | 9.45 ms | 9.46 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 7.97 ms | 7.96 ms | 7.98 ms | median | 483 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.04 ms | 8.03 ms | 8.05 ms | median | 483 |
| <a id="cpu-party-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 8.26 ms | 8.2 ms | 8.33 ms | median | 483 |
| <a id="cpu-party-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.05 ms | 8.04 ms | 8.07 ms | median | 483 |
| <a id="format-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.986 | 0.98 | 0.992 | mean | 490 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 101 kB | 100 kB | 101 kB | mean | 483 |
| <a id="in-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 100 kB | 99.9 kB | 101 kB | mean | 483 |
| <a id="in-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 200 B | 198 B | 201 B | mean | 483 |
| <a id="kits-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 483 |
| <a id="lists-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.01 | 1.01 | 1.02 | mean | 483 |
| <a id="rounds-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.11 | 2.1 | 2.12 | mean | 483 |
| <a id="rounds-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 483 |
| <a id="store-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.568 | 0.564 | 0.573 | mean | 862 |
| <a id="verify-bytes-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 102 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 26 ms | 26 ms | 26.1 ms | median | 483 |
| <a id="wall-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 11.5 ms | 11.5 ms | 11.6 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 9.8 ms | 9.74 ms | 9.85 ms | median | 483 |
| <a id="wall-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 16.2 ms | 16.2 ms | 16.3 ms | median | 483 |
| <a id="wall-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 15.2 ms | 14.8 ms | 35.9 ms | p90 | 483 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.53 | 0.478 | 0.582 | mean | 868 |
| <a id="attempts-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.89 | 1.72 | 2.09 | mean | 460 |
| <a id="attempts-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.89 | 1.72 | 2.09 | mean | 460 |
| <a id="bodies-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.41 | 3.23 | 3.63 | mean | 460 |
| <a id="bytes-attempt-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 37.6 kB | 37.6 kB | 37.6 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 78.2 kB | 71.7 kB | 86.2 kB | mean | 460 |
| <a id="bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 70.7 kB | 64.5 kB | 78.1 kB | mean | 460 |
| <a id="bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 7.58 kB | 7.17 kB | 8.07 kB | mean | 460 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 418 kB | 381 kB | 462 kB | mean | 460 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 417 kB | 381 kB | 461 kB | mean | 460 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 603 B | 595 B | 613 B | mean | 460 |
| <a id="cpu-coordinator-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 9.89 ms | 9.57 ms | 10.2 ms | median | 460 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 1.71 ms | 1.7 ms | 1.72 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 1.39 ms | 1.32 ms | 1.46 ms | median | 460 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 8.5 ms | 8.25 ms | 8.76 ms | median | 460 |
| <a id="cpu-party-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 16.6 ms | 16 ms | 17.3 ms | median | 460 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 9.66 ms | 9.61 ms | 9.72 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 14.4 ms | 13.9 ms | 15 ms | median | 460 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 9.42 ms | 9.38 ms | 9.46 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 8.19 ms | 7.81 ms | 8.58 ms | median | 460 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 8.33 ms | 8.09 ms | 8.58 ms | median | 460 |
| <a id="cpu-party-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 8.28 ms | 7.88 ms | 8.68 ms | median | 460 |
| <a id="cpu-party-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 8.34 ms | 8.09 ms | 8.58 ms | median | 460 |
| <a id="format-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.983 | 0.972 | 0.992 | mean | 468 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 106 kB | 96.5 kB | 117 kB | mean | 460 |
| <a id="in-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 106 kB | 96.3 kB | 117 kB | mean | 460 |
| <a id="in-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 201 B | 198 B | 204 B | mean | 460 |
| <a id="kits-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 460 |
| <a id="lists-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.02 | 1.01 | 1.03 | mean | 460 |
| <a id="rounds-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.16 | 2.08 | 2.25 | mean | 460 |
| <a id="rounds-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 460 |
| <a id="store-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 307 kB | 307 kB | 307 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.539 | 0.492 | 0.587 | mean | 868 |
| <a id="verify-bytes-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 26.8 ms | 25.8 ms | 27.8 ms | median | 460 |
| <a id="wall-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 11.5 ms | 11.5 ms | 11.6 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 9.96 ms | 9.49 ms | 10.4 ms | median | 460 |
| <a id="wall-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 16.8 ms | 16.3 ms | 17.4 ms | median | 460 |
| <a id="wall-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 29.3 ms | 14.7 ms | 59.1 ms | p90 | 460 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 2, circuits = short, streams = aes, keygen = run, guards = all

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>accept | 0.534 | 0.525 | 0.542 | mean | 864 |
| <a id="attempts-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts | 1.87 | 1.85 | 1.9 | mean | 461 |
| <a id="attempts-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.87 | 1.85 | 1.9 | mean | 461 |
| <a id="bodies-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bodies | 3.42 | 3.41 | 3.42 | mean | 461 |
| <a id="bytes-attempt-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 39.5 kB | 39.5 kB | 39.5 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-later | 81.6 kB | 80.5 kB | 82.7 kB | mean | 461 |
| <a id="bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-offline | 74 kB | 72.9 kB | 75.2 kB | mean | 461 |
| <a id="bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-online | 7.59 kB | 7.58 kB | 7.61 kB | mean | 461 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 452 kB | 445 kB | 459 kB | mean | 461 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 451 kB | 444 kB | 458 kB | mean | 461 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 610 B | 606 B | 613 B | mean | 461 |
| <a id="cpu-coordinator-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 10 ms | 10 ms | 10.1 ms | median | 461 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.78 ms | 1.77 ms | 1.79 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.43 ms | 1.42 ms | 1.44 ms | median | 461 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.59 ms | 8.58 ms | 8.61 ms | median | 461 |
| <a id="cpu-party-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party | 17.3 ms | 17.2 ms | 17.4 ms | median | 461 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 10.1 ms | 10.1 ms | 10.2 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 15 ms | 14.9 ms | 15.1 ms | median | 461 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 9.72 ms | 9.69 ms | 9.76 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 8.66 ms | 8.58 ms | 8.73 ms | median | 461 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.44 ms | 8.42 ms | 8.46 ms | median | 461 |
| <a id="cpu-party-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 8.89 ms | 8.81 ms | 8.98 ms | median | 461 |
| <a id="cpu-party-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.46 ms | 8.44 ms | 8.48 ms | median | 461 |
| <a id="format-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>format-rate | 0.968 | 0.963 | 0.974 | mean | 476 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 113 kB | 111 kB | 115 kB | mean | 461 |
| <a id="in-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 113 kB | 111 kB | 115 kB | mean | 461 |
| <a id="in-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 203 B | 202 B | 204 B | mean | 461 |
| <a id="kits-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 461 |
| <a id="lists-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.03 | 1.04 | mean | 461 |
| <a id="rounds-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-offline | 17 | 17 | 17 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.17 | 2.16 | 2.18 | mean | 461 |
| <a id="rounds-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 7 | p90 | 461 |
| <a id="store-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>store-pool | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>test-rate | 0.551 | 0.539 | 0.562 | mean | 864 |
| <a id="verify-bytes-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-time | 103 µs | 100 µs | 106 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall | 27.6 ms | 27.4 ms | 27.7 ms | median | 461 |
| <a id="wall-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-keygen | 11.9 ms | 11.9 ms | 12 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-offline | 10.5 ms | 10.4 ms | 10.6 ms | median | 461 |
| <a id="wall-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online | 17.1 ms | 17 ms | 17.1 ms | median | 461 |
| <a id="wall-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 29.5 ms | 14.9 ms | 74.3 ms | p90 | 461 |

<a id="t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.613 | 0.594 | 0.632 | mean | 858 |
| <a id="attempts-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.63 | 1.58 | 1.68 | mean | 526 |
| <a id="attempts-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.63 | 1.58 | 1.68 | mean | 526 |
| <a id="bodies-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.22 | 3.2 | 3.24 | mean | 526 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 30.3 kB | 30.3 kB | 30.3 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 56.3 kB | 54.4 kB | 58.2 kB | mean | 526 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 49.7 kB | 47.9 kB | 51.7 kB | mean | 526 |
| <a id="bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.51 kB | 6.47 kB | 6.55 kB | mean | 526 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 369 kB | 355 kB | 383 kB | mean | 526 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 368 kB | 355 kB | 382 kB | mean | 526 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 688 B | 688 B | 689 B | mean | 526 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 16.6 ms | 16.6 ms | 16.6 ms | median | 526 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.8 ms | 1.77 ms | 1.83 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.58 ms | 1.56 ms | 1.6 ms | median | 526 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15 ms | 15 ms | 15 ms | median | 526 |
| <a id="cpu-party-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 22.4 ms | 22.3 ms | 22.5 ms | median | 526 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 10 ms | 9.94 ms | 10.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 18.6 ms | 18.5 ms | 18.7 ms | median | 526 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 9.68 ms | 9.68 ms | 9.69 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 7.3 ms | 7.2 ms | 7.39 ms | median | 526 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15 ms | 15 ms | 15 ms | median | 526 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 7.34 ms | 7.25 ms | 7.44 ms | median | 526 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15 ms | 15 ms | 15.1 ms | median | 526 |
| <a id="format-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.983 | 0.982 | 0.984 | mean | 535 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 92.2 kB | 88.9 kB | 95.8 kB | mean | 526 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 92 kB | 88.7 kB | 95.6 kB | mean | 526 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 229 B | 229 B | 230 B | mean | 526 |
| <a id="kits-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.27 | 6.25 | 6.28 | mean | 526 |
| <a id="lists-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.02 | 1.02 | mean | 526 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.11 | 3.1 | 3.11 | mean | 526 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 526 |
| <a id="store-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 466 kB | 466 kB | 466 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.624 | 0.603 | 0.644 | mean | 858 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 39.4 ms | 39.3 ms | 39.4 ms | median | 526 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 12.1 ms | 11.9 ms | 12.2 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 9.31 ms | 9.26 ms | 9.37 ms | median | 526 |
| <a id="wall-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 30.1 ms | 30 ms | 30.1 ms | median | 526 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 29.2 ms | 28.7 ms | 57.8 ms | p90 | 526 |

<a id="t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.568 | 0.556 | 0.579 | mean | 865 |
| <a id="attempts-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.76 | 1.73 | 1.8 | mean | 491 |
| <a id="attempts-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.76 | 1.73 | 1.8 | mean | 491 |
| <a id="bodies-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.31 | 3.27 | 3.35 | mean | 491 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 30.3 kB | 30.3 kB | 30.3 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 60 kB | 58.3 kB | 61.7 kB | mean | 491 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 53.3 kB | 51.7 kB | 54.9 kB | mean | 491 |
| <a id="bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 6.7 kB | 6.62 kB | 6.78 kB | mean | 491 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 390 kB | 379 kB | 402 kB | mean | 491 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 389 kB | 378 kB | 402 kB | mean | 491 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 693 B | 693 B | 694 B | mean | 491 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 16.7 ms | 16.6 ms | 16.8 ms | median | 491 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 1.83 ms | 1.79 ms | 1.86 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 1.49 ms | 1.46 ms | 1.51 ms | median | 491 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15.2 ms | 15.2 ms | 15.3 ms | median | 491 |
| <a id="cpu-party-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 23 ms | 22.8 ms | 23.2 ms | median | 491 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 9.99 ms | 9.86 ms | 10.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 19.1 ms | 18.9 ms | 19.3 ms | median | 491 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 9.63 ms | 9.56 ms | 9.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 7.69 ms | 7.53 ms | 7.85 ms | median | 491 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 15.3 ms | 15.2 ms | 15.3 ms | median | 491 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 7.76 ms | 7.6 ms | 7.92 ms | median | 491 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 15.3 ms | 15.2 ms | 15.3 ms | median | 491 |
| <a id="format-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.978 | 0.977 | 0.979 | mean | 502 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 98.8 kB | 95.9 kB | 102 kB | mean | 491 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 98.5 kB | 95.6 kB | 102 kB | mean | 491 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 231 B | 231 B | 231 B | mean | 491 |
| <a id="kits-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.38 | 6.34 | 6.42 | mean | 491 |
| <a id="lists-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.02 | 1.02 | 1.02 | mean | 491 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.15 | 3.14 | 3.16 | mean | 491 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 491 |
| <a id="store-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 333 kB | 333 kB | 333 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.58 | 0.568 | 0.593 | mean | 865 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.7 µs | 99.6 µs | 99.8 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 40.2 ms | 39.9 ms | 40.4 ms | median | 491 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 12 ms | 11.8 ms | 12.2 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 9.64 ms | 9.48 ms | 9.8 ms | median | 491 |
| <a id="wall-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 30.5 ms | 30.4 ms | 30.6 ms | median | 491 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 42.9 ms | 28.7 ms | 71.3 ms | p90 | 491 |

<a id="t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = short, streams = aes, keygen = run, guards = all

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>accept | 0.562 | 0.553 | 0.572 | mean | 859 |
| <a id="attempts-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts | 1.78 | 1.75 | 1.81 | mean | 483 |
| <a id="attempts-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.78 | 1.75 | 1.81 | mean | 483 |
| <a id="bodies-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bodies | 3.32 | 3.28 | 3.36 | mean | 483 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 32.1 kB | 32.1 kB | 32.2 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 72.6 kB | 72.6 kB | 72.6 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-later | 64.2 kB | 63 kB | 65.5 kB | mean | 483 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-offline | 57.5 kB | 56.2 kB | 58.8 kB | mean | 483 |
| <a id="bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.72 kB | 6.64 kB | 6.8 kB | mean | 483 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 430 kB | 421 kB | 440 kB | mean | 483 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 429 kB | 420 kB | 439 kB | mean | 483 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 702 B | 699 B | 705 B | mean | 483 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 17.2 ms | 17.1 ms | 17.3 ms | median | 483 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.96 ms | 1.91 ms | 2.01 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.63 ms | 1.62 ms | 1.64 ms | median | 483 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.6 ms | 15.5 ms | 15.7 ms | median | 483 |
| <a id="cpu-party-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party | 24.2 ms | 24.1 ms | 24.2 ms | median | 483 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 10.5 ms | 10.4 ms | 10.6 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 20.1 ms | 20.1 ms | 20.2 ms | median | 483 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 9.89 ms | 9.84 ms | 9.93 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 8.39 ms | 8.36 ms | 8.42 ms | median | 483 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.7 ms | 15.5 ms | 15.8 ms | median | 483 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 8.58 ms | 8.57 ms | 8.59 ms | median | 483 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.7 ms | 15.6 ms | 15.8 ms | median | 483 |
| <a id="format-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>format-rate | 0.964 | 0.961 | 0.967 | mean | 501 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 108 kB | 105 kB | 110 kB | mean | 483 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 107 kB | 105 kB | 110 kB | mean | 483 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 234 B | 233 B | 235 B | mean | 483 |
| <a id="kits-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>kits-used | 6.42 | 6.36 | 6.49 | mean | 483 |
| <a id="lists-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>lists | 1.04 | 1.03 | 1.04 | mean | 483 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-offline | 17 | 17 | 17 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.18 | 3.16 | 3.2 | mean | 483 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3.8 | 3 | 7 | p90 | 483 |
| <a id="store-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>store | 61.7 kB | 61.7 kB | 61.7 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>store-pool | 465 kB | 465 kB | 465 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>test-rate | 0.583 | 0.571 | 0.595 | mean | 859 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-time | 99.9 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall | 41.8 ms | 41.6 ms | 42 ms | median | 483 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-keygen | 12.5 ms | 12.3 ms | 12.7 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-offline | 10.5 ms | 10.5 ms | 10.5 ms | median | 483 |
| <a id="wall-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online | 31.3 ms | 31.1 ms | 31.5 ms | median | 483 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 41.7 ms | 29.1 ms | 72.2 ms | p90 | 483 |

<a id="t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 5, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 317 kB | 267 kB | 801 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 185 ms | 184 ms | 186 ms | median | 16 |

<a id="t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 5, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 248 kB | 233 kB | 466 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 211 ms | 210 ms | 215 ms | median | 16 |

<a id="t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 5, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.542 | 0.535 | 0.549 | mean | 288 |
| <a id="attempts-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.85 | 1.82 | 1.87 | mean | 156 |
| <a id="attempts-used-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.85 | 1.82 | 1.87 | mean | 156 |
| <a id="bodies-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.4 | 3.38 | 3.43 | mean | 156 |
| <a id="bytes-attempt-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 68.6 kB | 68.6 kB | 68.6 kB | mean | 288 |
| <a id="bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 96 kB | 96 kB | 96 kB | mean | 2 |
| <a id="bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 133 kB | 131 kB | 134 kB | mean | 156 |
| <a id="bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 127 kB | 125 kB | 128 kB | mean | 156 |
| <a id="bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.11 kB | 6.07 kB | 6.15 kB | mean | 156 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 523 kB | 523 kB | 523 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 533 kB | 526 kB | 540 kB | mean | 156 |
| <a id="coordinator-bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 532 kB | 525 kB | 539 kB | mean | 156 |
| <a id="coordinator-bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.02 kB | 1.02 kB | 1.02 kB | mean | 156 |
| <a id="cpu-coordinator-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 9.95 ms | 9.92 ms | 9.98 ms | median | 156 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.97 ms | 1.95 ms | 1.99 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.31 ms | 1.3 ms | 1.31 ms | median | 156 |
| <a id="cpu-coordinator-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.64 ms | 8.61 ms | 8.68 ms | median | 156 |
| <a id="cpu-party-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 72.7 ms | 72.3 ms | 73.2 ms | median | 156 |
| <a id="cpu-party-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 17.9 ms | 17.9 ms | 17.9 ms | median | 2 |
| <a id="cpu-party-mean-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 72.4 ms | 71.9 ms | 72.8 ms | median | 156 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 17.7 ms | 17.6 ms | 17.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 64.1 ms | 63.6 ms | 64.5 ms | median | 156 |
| <a id="cpu-party-mean-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.33 ms | 8.3 ms | 8.36 ms | median | 156 |
| <a id="cpu-party-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 64.4 ms | 64 ms | 64.8 ms | median | 156 |
| <a id="cpu-party-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.35 ms | 8.32 ms | 8.38 ms | median | 156 |
| <a id="format-rate-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.963 | 0.963 | 0.963 | mean | 162 |
| <a id="in-bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 107 kB | 105 kB | 108 kB | mean | 156 |
| <a id="in-bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 106 kB | 105 kB | 108 kB | mean | 156 |
| <a id="in-bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 204 B | 204 B | 204 B | mean | 156 |
| <a id="kits-used-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 156 |
| <a id="lists-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.04 | 1.04 | 1.04 | mean | 156 |
| <a id="rounds-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.17 | 2.16 | 2.18 | mean | 156 |
| <a id="rounds-online-p90-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 156 |
| <a id="store-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 48.5 kB | 48.5 kB | 48.5 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 275 kB | 275 kB | 275 kB | mean | 1 |
| <a id="test-rate-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.562 | 0.556 | 0.569 | mean | 288 |
| <a id="verify-bytes-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.8 µs | 99.6 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 84 ms | 83.6 ms | 84.4 ms | median | 156 |
| <a id="wall-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 20.2 ms | 20.2 ms | 20.3 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 67 ms | 66.6 ms | 67.3 ms | median | 156 |
| <a id="wall-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 17 ms | 16.9 ms | 17.1 ms | median | 156 |
| <a id="wall-online-p90-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 29.7 ms | 15 ms | 60.4 ms | p90 | 156 |

<a id="t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 5, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.547 | 0.51 | 0.583 | mean | 287 |
| <a id="attempts-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.83 | 1.71 | 1.96 | mean | 157 |
| <a id="attempts-used-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.83 | 1.71 | 1.96 | mean | 157 |
| <a id="bodies-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.32 | 3.25 | 3.41 | mean | 157 |
| <a id="bytes-attempt-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 59.3 kB | 59.3 kB | 59.3 kB | mean | 288 |
| <a id="bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 96 kB | 96 kB | 96 kB | mean | 2 |
| <a id="bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 114 kB | 107 kB | 122 kB | mean | 157 |
| <a id="bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 109 kB | 102 kB | 117 kB | mean | 157 |
| <a id="bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.01 kB | 4.9 kB | 5.13 kB | mean | 157 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 523 kB | 523 kB | 523 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 528 kB | 494 kB | 568 kB | mean | 157 |
| <a id="coordinator-bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 527 kB | 493 kB | 566 kB | mean | 157 |
| <a id="coordinator-bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.15 kB | 1.14 kB | 1.17 kB | mean | 157 |
| <a id="cpu-coordinator-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 16.7 ms | 16.5 ms | 16.8 ms | median | 157 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 1.94 ms | 1.92 ms | 1.96 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.33 ms | 1.29 ms | 1.38 ms | median | 157 |
| <a id="cpu-coordinator-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.3 ms | 15.2 ms | 15.4 ms | median | 157 |
| <a id="cpu-party-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 80.9 ms | 78.2 ms | 83.6 ms | median | 157 |
| <a id="cpu-party-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 17.8 ms | 17.8 ms | 17.8 ms | median | 2 |
| <a id="cpu-party-mean-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 80.1 ms | 77.6 ms | 82.6 ms | median | 157 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 17.5 ms | 17.5 ms | 17.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 64.8 ms | 62.4 ms | 67.2 ms | median | 157 |
| <a id="cpu-party-mean-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.3 ms | 15.2 ms | 15.5 ms | median | 157 |
| <a id="cpu-party-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 65.6 ms | 63.1 ms | 68.1 ms | median | 157 |
| <a id="cpu-party-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.4 ms | 15.2 ms | 15.5 ms | median | 157 |
| <a id="format-rate-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.981 | 0.973 | 0.988 | mean | 160 |
| <a id="in-bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 106 kB | 98.8 kB | 114 kB | mean | 157 |
| <a id="in-bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 105 kB | 98.5 kB | 113 kB | mean | 157 |
| <a id="in-bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 231 B | 228 B | 233 B | mean | 157 |
| <a id="kits-used-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.38 | 6.29 | 6.49 | mean | 157 |
| <a id="lists-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.01 | 1.03 | mean | 157 |
| <a id="rounds-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.15 | 3.11 | 3.19 | mean | 157 |
| <a id="rounds-online-p90-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3.4 | 3 | 7 | p90 | 157 |
| <a id="store-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 48.5 kB | 48.5 kB | 48.5 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 266 kB | 266 kB | 266 kB | mean | 1 |
| <a id="test-rate-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.557 | 0.524 | 0.59 | mean | 287 |
| <a id="verify-bytes-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 98.3 ms | 95.4 ms | 101 ms | median | 157 |
| <a id="wall-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 20 ms | 20 ms | 20 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 67.6 ms | 65 ms | 70.2 ms | median | 157 |
| <a id="wall-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 30.7 ms | 30.4 ms | 30.9 ms | median | 157 |
| <a id="wall-online-p90-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 35 ms | 28.8 ms | 71.8 ms | p90 | 157 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 127 kB | 104 kB | 210 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 53 ms | 52.3 ms | 54.8 ms | median | 16 |

<a id="t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 78 kB | 78 kB | 78 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 77.1 ms | 73.4 ms | 81.1 ms | median | 16 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 121 kB | 107 kB | 207 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 54.6 ms | 52.9 ms | 56 ms | median | 16 |

<a id="t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 83.1 kB | 78 kB | 156 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 76.4 ms | 72 ms | 82.3 ms | median | 16 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.526 | 0.499 | 0.553 | mean | 857 |
| <a id="attempts-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.9 | 1.81 | 2 | mean | 451 |
| <a id="attempts-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.9 | 1.81 | 2 | mean | 451 |
| <a id="bodies-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.41 | 3.34 | 3.48 | mean | 451 |
| <a id="bytes-attempt-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 28.2 kB | 28.2 kB | 28.2 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 74.6 kB | 74.6 kB | 74.6 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 60.1 kB | 56.9 kB | 63.7 kB | mean | 451 |
| <a id="bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 54 kB | 50.9 kB | 57.4 kB | mean | 451 |
| <a id="bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.11 kB | 5.99 kB | 6.24 kB | mean | 451 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 754 kB | 712 kB | 802 kB | mean | 451 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 753 kB | 711 kB | 801 kB | mean | 451 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 996 B | 994 B | 997 B | mean | 451 |
| <a id="cpu-coordinator-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 10.5 ms | 10.4 ms | 10.7 ms | median | 451 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 2.39 ms | 2.38 ms | 2.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.8 ms | 1.75 ms | 1.85 ms | median | 451 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.72 ms | 8.63 ms | 8.82 ms | median | 451 |
| <a id="cpu-party-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 18 ms | 17.7 ms | 18.4 ms | median | 451 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 12.3 ms | 12.3 ms | 12.4 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 15.5 ms | 15.2 ms | 15.9 ms | median | 451 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 12 ms | 12 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 9.53 ms | 9.26 ms | 9.81 ms | median | 451 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.39 ms | 8.3 ms | 8.48 ms | median | 451 |
| <a id="cpu-party-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 9.66 ms | 9.39 ms | 9.93 ms | median | 451 |
| <a id="cpu-party-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.42 ms | 8.33 ms | 8.5 ms | median | 451 |
| <a id="format-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.991 | 0.991 | 0.992 | mean | 455 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 108 kB | 102 kB | 115 kB | mean | 451 |
| <a id="in-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 108 kB | 102 kB | 114 kB | mean | 451 |
| <a id="in-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 199 B | 199 B | 199 B | mean | 451 |
| <a id="kits-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 451 |
| <a id="lists-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.01 | 1.01 | 1.01 | mean | 451 |
| <a id="rounds-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.14 | 2.12 | 2.17 | mean | 451 |
| <a id="rounds-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 451 |
| <a id="store-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 90.2 kB | 90.2 kB | 90.2 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 430 kB | 430 kB | 430 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.531 | 0.504 | 0.558 | mean | 857 |
| <a id="verify-bytes-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 29.2 ms | 28.7 ms | 29.7 ms | median | 451 |
| <a id="wall-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 15 ms | 15 ms | 15.1 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 12 ms | 11.7 ms | 12.4 ms | median | 451 |
| <a id="wall-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 17.2 ms | 17 ms | 17.3 ms | median | 451 |
| <a id="wall-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 30 ms | 15.1 ms | 45.5 ms | p90 | 451 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.507 | 0.491 | 0.523 | mean | 866 |
| <a id="attempts-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.97 | 1.91 | 2.04 | mean | 439 |
| <a id="attempts-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.97 | 1.91 | 2.04 | mean | 439 |
| <a id="bodies-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.44 | 3.41 | 3.47 | mean | 439 |
| <a id="bytes-attempt-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 28.2 kB | 28.2 kB | 28.2 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 74.6 kB | 74.6 kB | 74.6 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 61.6 kB | 59.8 kB | 63.6 kB | mean | 439 |
| <a id="bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 55.5 kB | 53.6 kB | 57.4 kB | mean | 439 |
| <a id="bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 6.17 kB | 6.12 kB | 6.22 kB | mean | 439 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 764 kB | 739 kB | 791 kB | mean | 439 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 763 kB | 738 kB | 790 kB | mean | 439 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 1.02 kB | 1.01 kB | 1.02 kB | mean | 439 |
| <a id="cpu-coordinator-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 10.6 ms | 10.5 ms | 10.7 ms | median | 439 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 2.36 ms | 2.35 ms | 2.37 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 1.82 ms | 1.79 ms | 1.85 ms | median | 439 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 8.78 ms | 8.73 ms | 8.82 ms | median | 439 |
| <a id="cpu-party-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 18.4 ms | 18.2 ms | 18.6 ms | median | 439 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 13.9 ms | 13.1 ms | 14.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 15.7 ms | 15.5 ms | 15.9 ms | median | 439 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 12.2 ms | 12.1 ms | 12.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 9.66 ms | 9.48 ms | 9.85 ms | median | 439 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 8.43 ms | 8.39 ms | 8.47 ms | median | 439 |
| <a id="cpu-party-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 9.95 ms | 9.78 ms | 10.1 ms | median | 439 |
| <a id="cpu-party-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 8.45 ms | 8.42 ms | 8.49 ms | median | 439 |
| <a id="format-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.971 | 0.97 | 0.972 | mean | 452 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 111 kB | 107 kB | 115 kB | mean | 439 |
| <a id="in-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 111 kB | 107 kB | 114 kB | mean | 439 |
| <a id="in-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 203 B | 203 B | 203 B | mean | 439 |
| <a id="kits-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 439 |
| <a id="lists-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.03 | 1.03 | 1.03 | mean | 439 |
| <a id="rounds-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.18 | 2.17 | 2.18 | mean | 439 |
| <a id="rounds-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 3 | 2 | 5 | p90 | 439 |
| <a id="store-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 90.2 kB | 90.2 kB | 90.2 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 317 kB | 317 kB | 317 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.522 | 0.505 | 0.539 | mean | 866 |
| <a id="verify-bytes-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.9 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 29.3 ms | 29.1 ms | 29.6 ms | median | 439 |
| <a id="wall-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 16.9 ms | 16 ms | 17.7 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 12.1 ms | 11.9 ms | 12.3 ms | median | 439 |
| <a id="wall-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 17.2 ms | 17.2 ms | 17.3 ms | median | 439 |
| <a id="wall-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 30 ms | 15.1 ms | 45.9 ms | p90 | 439 |

<a id="t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.551 | 0.55 | 0.551 | mean | 857 |
| <a id="attempts-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.82 | 1.81 | 1.82 | mean | 472 |
| <a id="attempts-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.82 | 1.81 | 1.82 | mean | 472 |
| <a id="bodies-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.33 | 3.28 | 3.38 | mean | 472 |
| <a id="bytes-attempt-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 21.3 kB | 21.3 kB | 21.3 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 74.6 kB | 74.6 kB | 74.6 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 44 kB | 43.7 kB | 44.2 kB | mean | 472 |
| <a id="bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 39 kB | 38.8 kB | 39.1 kB | mean | 472 |
| <a id="bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.02 kB | 4.94 kB | 5.1 kB | mean | 472 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 719 kB | 716 kB | 722 kB | mean | 472 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 718 kB | 715 kB | 721 kB | mean | 472 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.17 kB | 1.16 kB | 1.18 kB | mean | 472 |
| <a id="cpu-coordinator-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 17.5 ms | 17.4 ms | 17.5 ms | median | 472 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 2.32 ms | 2.31 ms | 2.33 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2 ms | 2 ms | 2.01 ms | median | 472 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.5 ms | 15.4 ms | 15.5 ms | median | 472 |
| <a id="cpu-party-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 25 ms | 24.8 ms | 25.1 ms | median | 472 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 12.3 ms | 12.3 ms | 12.4 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 20.4 ms | 20.3 ms | 20.5 ms | median | 472 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 12 ms | 11.9 ms | 12 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 9.36 ms | 9.33 ms | 9.39 ms | median | 472 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.5 ms | 15.4 ms | 15.6 ms | median | 472 |
| <a id="cpu-party-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 9.48 ms | 9.44 ms | 9.51 ms | median | 472 |
| <a id="cpu-party-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.5 ms | 15.4 ms | 15.6 ms | median | 472 |
| <a id="format-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.967 | 0.959 | 0.975 | mean | 488 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 103 kB | 102 kB | 103 kB | mean | 472 |
| <a id="in-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 103 kB | 102 kB | 103 kB | mean | 472 |
| <a id="in-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 233 B | 231 B | 236 B | mean | 472 |
| <a id="kits-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.43 | 6.35 | 6.5 | mean | 472 |
| <a id="lists-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.03 | 1.04 | mean | 472 |
| <a id="rounds-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.18 | 3.14 | 3.21 | mean | 472 |
| <a id="rounds-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 472 |
| <a id="store-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 90.2 kB | 90.2 kB | 90.2 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 420 kB | 420 kB | 420 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.569 | 0.565 | 0.574 | mean | 857 |
| <a id="verify-bytes-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 43.1 ms | 42.9 ms | 43.3 ms | median | 472 |
| <a id="wall-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 15 ms | 14.9 ms | 15.1 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 12.1 ms | 12 ms | 12.1 ms | median | 472 |
| <a id="wall-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 31 ms | 30.8 ms | 31.2 ms | median | 472 |
| <a id="wall-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 43.2 ms | 28.9 ms | 72.5 ms | p90 | 472 |

<a id="t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.556 | 0.549 | 0.563 | mean | 867 |
| <a id="attempts-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.8 | 1.78 | 1.82 | mean | 482 |
| <a id="attempts-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.8 | 1.78 | 1.82 | mean | 482 |
| <a id="bodies-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.36 | 3.35 | 3.37 | mean | 482 |
| <a id="bytes-attempt-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 21.3 kB | 21.3 kB | 21.3 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 74.6 kB | 74.6 kB | 74.6 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 43.2 kB | 42.6 kB | 43.8 kB | mean | 482 |
| <a id="bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 38.1 kB | 37.5 kB | 38.8 kB | mean | 482 |
| <a id="bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 5.06 kB | 5.05 kB | 5.07 kB | mean | 482 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 694 kB | 683 kB | 706 kB | mean | 482 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 693 kB | 682 kB | 705 kB | mean | 482 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 1.16 kB | 1.16 kB | 1.17 kB | mean | 482 |
| <a id="cpu-coordinator-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 17.5 ms | 17.4 ms | 17.5 ms | median | 482 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 2.35 ms | 2.34 ms | 2.36 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 2.01 ms | 2.01 ms | 2.02 ms | median | 482 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 482 |
| <a id="cpu-party-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 24.9 ms | 24.8 ms | 24.9 ms | median | 482 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 12.2 ms | 12.2 ms | 12.3 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 20.1 ms | 20.1 ms | 20.2 ms | median | 482 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 11.8 ms | 11.8 ms | 11.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 9.08 ms | 9.05 ms | 9.1 ms | median | 482 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 15.5 ms | 15.4 ms | 15.5 ms | median | 482 |
| <a id="cpu-party-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 9.39 ms | 9.34 ms | 9.43 ms | median | 482 |
| <a id="cpu-party-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 482 |
| <a id="format-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.974 | 0.967 | 0.98 | mean | 495 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 101 kB | 99 kB | 102 kB | mean | 482 |
| <a id="in-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 100 kB | 98.8 kB | 102 kB | mean | 482 |
| <a id="in-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 233 B | 231 B | 234 B | mean | 482 |
| <a id="kits-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.44 | 6.42 | 6.46 | mean | 482 |
| <a id="lists-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.03 | 1.02 | 1.03 | mean | 482 |
| <a id="rounds-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.17 | 3.16 | 3.19 | mean | 482 |
| <a id="rounds-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 4 | 3 | 10 | p90 | 482 |
| <a id="store-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 90.2 kB | 90.2 kB | 90.2 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 278 kB | 278 kB | 278 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.571 | 0.567 | 0.575 | mean | 867 |
| <a id="verify-bytes-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 42.8 ms | 42.7 ms | 42.9 ms | median | 482 |
| <a id="wall-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 14.7 ms | 14.7 ms | 14.7 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 11.8 ms | 11.8 ms | 11.9 ms | median | 482 |
| <a id="wall-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 31 ms | 30.9 ms | 31 ms | median | 482 |
| <a id="wall-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 43.1 ms | 28.8 ms | 101 ms | p90 | 482 |

<a id="t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 9, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 314 kB | 279 kB | 557 kB | mean | 16 |
| <a id="wall-first-t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 200 ms | 199 ms | 201 ms | median | 16 |

<a id="t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 9, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 236 kB | 236 kB | 236 kB | mean | 16 |
| <a id="wall-first-t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 223 ms | 223 ms | 224 ms | median | 16 |

<a id="t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 9, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.578 | 0.496 | 0.662 | mean | 282 |
| <a id="attempts-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.73 | 1.51 | 2.01 | mean | 163 |
| <a id="attempts-used-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.73 | 1.51 | 2.01 | mean | 163 |
| <a id="bodies-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.33 | 3.13 | 3.59 | mean | 163 |
| <a id="bytes-attempt-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 71 kB | 71 kB | 71 kB | mean | 288 |
| <a id="bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 104 kB | 104 kB | 104 kB | mean | 2 |
| <a id="bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 131 kB | 116 kB | 150 kB | mean | 163 |
| <a id="bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 125 kB | 111 kB | 144 kB | mean | 163 |
| <a id="bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.57 kB | 5.25 kB | 5.99 kB | mean | 163 |
| <a id="coordinator-bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 919 kB | 814 kB | 1.05 MB | mean | 163 |
| <a id="coordinator-bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 917 kB | 812 kB | 1.05 MB | mean | 163 |
| <a id="coordinator-bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.82 kB | 1.79 kB | 1.85 kB | mean | 163 |
| <a id="cpu-coordinator-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 11 ms | 10.5 ms | 11.5 ms | median | 163 |
| <a id="cpu-coordinator-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 2.93 ms | 2.92 ms | 2.94 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.87 ms | 1.75 ms | 1.98 ms | median | 163 |
| <a id="cpu-coordinator-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 9.14 ms | 8.8 ms | 9.47 ms | median | 163 |
| <a id="cpu-party-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 75.5 ms | 70.9 ms | 80 ms | median | 163 |
| <a id="cpu-party-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 22.7 ms | 22.7 ms | 22.7 ms | median | 2 |
| <a id="cpu-party-mean-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 74.9 ms | 70.3 ms | 79.5 ms | median | 163 |
| <a id="cpu-party-mean-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 22.1 ms | 22.1 ms | 22.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 66.5 ms | 62.2 ms | 70.8 ms | median | 163 |
| <a id="cpu-party-mean-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.45 ms | 8.16 ms | 8.73 ms | median | 163 |
| <a id="cpu-party-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 67 ms | 62.8 ms | 71.3 ms | median | 163 |
| <a id="cpu-party-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.47 ms | 8.19 ms | 8.76 ms | median | 163 |
| <a id="format-rate-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.976 | 0.959 | 0.989 | mean | 167 |
| <a id="in-bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 102 kB | 90.4 kB | 117 kB | mean | 163 |
| <a id="in-bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 102 kB | 90.2 kB | 117 kB | mean | 163 |
| <a id="in-bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 202 B | 199 B | 206 B | mean | 163 |
| <a id="kits-used-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 163 |
| <a id="lists-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.01 | 1.04 | mean | 163 |
| <a id="rounds-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.13 | 2.05 | 2.24 | mean | 163 |
| <a id="rounds-online-p90-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 163 |
| <a id="store-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 58.3 kB | 58.3 kB | 58.3 kB | mean | 2 |
| <a id="store-pool-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 281 kB | 281 kB | 281 kB | mean | 1 |
| <a id="test-rate-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.592 | 0.517 | 0.669 | mean | 282 |
| <a id="verify-bytes-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 88 ms | 82.8 ms | 93.2 ms | median | 163 |
| <a id="wall-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 25.8 ms | 25.8 ms | 25.8 ms | median | 2 |
| <a id="wall-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 70.4 ms | 65.8 ms | 74.9 ms | median | 163 |
| <a id="wall-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 17.6 ms | 17 ms | 18.3 ms | median | 163 |
| <a id="wall-online-p90-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 16.8 ms | 15.7 ms | 48.3 ms | p90 | 163 |

<a id="t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 9, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.528 | 0.514 | 0.542 | mean | 286 |
| <a id="attempts-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.89 | 1.84 | 1.95 | mean | 151 |
| <a id="attempts-used-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.89 | 1.84 | 1.95 | mean | 151 |
| <a id="bodies-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.38 | 3.35 | 3.41 | mean | 151 |
| <a id="bytes-attempt-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 59.7 kB | 59.6 kB | 59.7 kB | mean | 288 |
| <a id="bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 104 kB | 104 kB | 104 kB | mean | 2 |
| <a id="bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 118 kB | 116 kB | 120 kB | mean | 151 |
| <a id="bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 114 kB | 112 kB | 116 kB | mean | 151 |
| <a id="bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 4.07 kB | 4.03 kB | 4.1 kB | mean | 151 |
| <a id="coordinator-bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 988 kB | 969 kB | 1.01 MB | mean | 151 |
| <a id="coordinator-bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 986 kB | 967 kB | 1.01 MB | mean | 151 |
| <a id="coordinator-bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 2.09 kB | 2.07 kB | 2.12 kB | mean | 151 |
| <a id="cpu-coordinator-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 17.8 ms | 17.8 ms | 17.9 ms | median | 151 |
| <a id="cpu-coordinator-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 2.87 ms | 2.84 ms | 2.89 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2.26 ms | 2.15 ms | 2.37 ms | median | 151 |
| <a id="cpu-coordinator-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.5 ms | 15.5 ms | 15.6 ms | median | 151 |
| <a id="cpu-party-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 86.8 ms | 85.9 ms | 87.7 ms | median | 151 |
| <a id="cpu-party-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 22.2 ms | 22 ms | 22.4 ms | median | 2 |
| <a id="cpu-party-mean-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 86.5 ms | 85.6 ms | 87.4 ms | median | 151 |
| <a id="cpu-party-mean-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 21.7 ms | 21.4 ms | 22 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 70.8 ms | 70 ms | 71.6 ms | median | 151 |
| <a id="cpu-party-mean-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.7 ms | 15.6 ms | 15.8 ms | median | 151 |
| <a id="cpu-party-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 71.1 ms | 70.3 ms | 71.9 ms | median | 151 |
| <a id="cpu-party-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.8 ms | 15.7 ms | 15.8 ms | median | 151 |
| <a id="format-rate-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.974 | 0.961 | 0.987 | mean | 155 |
| <a id="in-bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 110 kB | 108 kB | 112 kB | mean | 151 |
| <a id="in-bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 110 kB | 107 kB | 112 kB | mean | 151 |
| <a id="in-bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 232 B | 230 B | 235 B | mean | 151 |
| <a id="kits-used-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.42 | 6.35 | 6.49 | mean | 151 |
| <a id="lists-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.01 | 1.04 | mean | 151 |
| <a id="rounds-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.18 | 3.14 | 3.22 | mean | 151 |
| <a id="rounds-online-p90-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 4 | 3 | 6 | p90 | 151 |
| <a id="store-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 58.3 kB | 58.3 kB | 58.3 kB | mean | 2 |
| <a id="store-pool-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 238 kB | 238 kB | 238 kB | mean | 1 |
| <a id="test-rate-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.542 | 0.535 | 0.549 | mean | 286 |
| <a id="verify-bytes-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 107 ms | 106 ms | 108 ms | median | 151 |
| <a id="wall-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 25.5 ms | 25.2 ms | 25.8 ms | median | 2 |
| <a id="wall-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 75.6 ms | 74.9 ms | 76.3 ms | median | 151 |
| <a id="wall-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 31.4 ms | 31.3 ms | 31.5 ms | median | 151 |
| <a id="wall-online-p90-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 43.9 ms | 29.3 ms | 58.7 ms | p90 | 151 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 130 kB | 113 kB | 220 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 66.6 ms | 64.5 ms | 72.6 ms | median | 16 |

<a id="t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 86.6 kB | 81.3 kB | 163 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 99.2 ms | 95.8 ms | 102 ms | median | 16 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 122 kB | 109 kB | 220 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 63.4 ms | 63.1 ms | 66.1 ms | median | 16 |

<a id="t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 91.5 kB | 81.3 kB | 163 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 96.9 ms | 95.7 ms | 99.9 ms | median | 16 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.508 | 0.499 | 0.516 | mean | 861 |
| <a id="attempts-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.97 | 1.94 | 2 | mean | 437 |
| <a id="attempts-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.97 | 1.94 | 2 | mean | 437 |
| <a id="bodies-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.47 | 3.43 | 3.5 | mean | 437 |
| <a id="bytes-attempt-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 25.2 kB | 25.2 kB | 25.2 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 55.6 kB | 54.7 kB | 56.6 kB | mean | 437 |
| <a id="bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 49.8 kB | 48.8 kB | 50.9 kB | mean | 437 |
| <a id="bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.79 kB | 5.74 kB | 5.84 kB | mean | 437 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.11 MB | 1.09 MB | 1.14 MB | mean | 437 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.11 MB | 1.09 MB | 1.13 MB | mean | 437 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.42 kB | 1.42 kB | 1.43 kB | mean | 437 |
| <a id="cpu-coordinator-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 11.6 ms | 11.6 ms | 11.6 ms | median | 437 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 3.1 ms | 3.1 ms | 3.11 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2.44 ms | 2.43 ms | 2.45 ms | median | 437 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 9.18 ms | 9.15 ms | 9.22 ms | median | 437 |
| <a id="cpu-party-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 22.2 ms | 22.2 ms | 22.2 ms | median | 437 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 16.8 ms | 16.8 ms | 16.8 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 19.2 ms | 19.1 ms | 19.2 ms | median | 437 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.4 ms | 16.4 ms | 16.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 13.1 ms | 13 ms | 13.2 ms | median | 437 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.63 ms | 8.59 ms | 8.67 ms | median | 437 |
| <a id="cpu-party-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 13.5 ms | 13.5 ms | 13.6 ms | median | 437 |
| <a id="cpu-party-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.65 ms | 8.61 ms | 8.69 ms | median | 437 |
| <a id="format-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.973 | 0.973 | 0.974 | mean | 449 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 111 kB | 109 kB | 114 kB | mean | 437 |
| <a id="in-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 111 kB | 109 kB | 113 kB | mean | 437 |
| <a id="in-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 203 B | 202 B | 204 B | mean | 437 |
| <a id="kits-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 437 |
| <a id="lists-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.03 | 1.04 | mean | 437 |
| <a id="rounds-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.19 | 2.17 | 2.2 | mean | 437 |
| <a id="rounds-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 437 |
| <a id="store-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.521 | 0.513 | 0.53 | mean | 861 |
| <a id="verify-bytes-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 34.6 ms | 34.6 ms | 34.6 ms | median | 437 |
| <a id="wall-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 20.4 ms | 20.4 ms | 20.5 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 16.7 ms | 16.6 ms | 16.8 ms | median | 437 |
| <a id="wall-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 17.9 ms | 17.8 ms | 17.9 ms | median | 437 |
| <a id="wall-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 30.6 ms | 15.5 ms | 62.3 ms | p90 | 437 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.516 | 0.509 | 0.522 | mean | 863 |
| <a id="attempts-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.94 | 1.92 | 1.96 | mean | 445 |
| <a id="attempts-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.94 | 1.92 | 1.96 | mean | 445 |
| <a id="bodies-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.37 | 3.33 | 3.41 | mean | 445 |
| <a id="bytes-attempt-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 25.2 kB | 25.2 kB | 25.2 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 54.6 kB | 54 kB | 55.2 kB | mean | 445 |
| <a id="bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 48.9 kB | 48.4 kB | 49.5 kB | mean | 445 |
| <a id="bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 5.63 kB | 5.58 kB | 5.69 kB | mean | 445 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 1.08 MB | 1.07 MB | 1.09 MB | mean | 445 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 1.08 MB | 1.06 MB | 1.09 MB | mean | 445 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 1.41 kB | 1.41 kB | 1.42 kB | mean | 445 |
| <a id="cpu-coordinator-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 11.2 ms | 11.1 ms | 11.2 ms | median | 445 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 3.05 ms | 3.03 ms | 3.06 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 2.23 ms | 2.22 ms | 2.25 ms | median | 445 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 8.93 ms | 8.87 ms | 8.98 ms | median | 445 |
| <a id="cpu-party-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 21.5 ms | 21.4 ms | 21.6 ms | median | 445 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 16.9 ms | 16.9 ms | 16.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 18.8 ms | 18.7 ms | 18.8 ms | median | 445 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 16.5 ms | 16.5 ms | 16.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 12.9 ms | 12.8 ms | 12.9 ms | median | 445 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 8.4 ms | 8.35 ms | 8.44 ms | median | 445 |
| <a id="cpu-party-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 13.2 ms | 13.1 ms | 13.2 ms | median | 445 |
| <a id="cpu-party-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 8.42 ms | 8.38 ms | 8.47 ms | median | 445 |
| <a id="format-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.976 | 0.974 | 0.978 | mean | 456 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 109 kB | 108 kB | 111 kB | mean | 445 |
| <a id="in-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 109 kB | 108 kB | 110 kB | mean | 445 |
| <a id="in-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 202 B | 202 B | 202 B | mean | 445 |
| <a id="kits-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 445 |
| <a id="lists-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.02 | 1.02 | 1.03 | mean | 445 |
| <a id="rounds-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.15 | 2.14 | 2.16 | mean | 445 |
| <a id="rounds-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 445 |
| <a id="store-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 276 kB | 276 kB | 276 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.528 | 0.521 | 0.536 | mean | 863 |
| <a id="verify-bytes-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 33.7 ms | 33.5 ms | 33.9 ms | median | 445 |
| <a id="wall-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 20.5 ms | 20.5 ms | 20.6 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 16.3 ms | 16.2 ms | 16.4 ms | median | 445 |
| <a id="wall-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 17.4 ms | 17.3 ms | 17.5 ms | median | 445 |
| <a id="wall-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 30.4 ms | 15.5 ms | 61.4 ms | p90 | 445 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 4, circuits = short, streams = aes, keygen = run, guards = all

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>accept | 0.567 | 0.559 | 0.574 | mean | 863 |
| <a id="attempts-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts | 1.76 | 1.74 | 1.79 | mean | 489 |
| <a id="attempts-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.76 | 1.74 | 1.79 | mean | 489 |
| <a id="bodies-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bodies | 3.32 | 3.3 | 3.34 | mean | 489 |
| <a id="bytes-attempt-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 25.8 kB | 25.8 kB | 25.8 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-later | 51.2 kB | 50.6 kB | 51.8 kB | mean | 489 |
| <a id="bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-offline | 45.6 kB | 45 kB | 46.3 kB | mean | 489 |
| <a id="bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.55 kB | 5.52 kB | 5.58 kB | mean | 489 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.07 MB | 1.05 MB | 1.08 MB | mean | 489 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.06 MB | 1.05 MB | 1.08 MB | mean | 489 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.4 kB | 1.4 kB | 1.41 kB | mean | 489 |
| <a id="cpu-coordinator-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 10.7 ms | 10.7 ms | 10.7 ms | median | 489 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 3.09 ms | 3.08 ms | 3.09 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 1.96 ms | 1.95 ms | 1.98 ms | median | 489 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 8.76 ms | 8.74 ms | 8.78 ms | median | 489 |
| <a id="cpu-party-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party | 20.2 ms | 20.1 ms | 20.2 ms | median | 489 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 17.1 ms | 17 ms | 17.2 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 17.4 ms | 17.4 ms | 17.5 ms | median | 489 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.5 ms | 16.5 ms | 16.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 11.6 ms | 11.6 ms | 11.7 ms | median | 489 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 8.27 ms | 8.24 ms | 8.29 ms | median | 489 |
| <a id="cpu-party-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 11.9 ms | 11.8 ms | 12 ms | median | 489 |
| <a id="cpu-party-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 8.3 ms | 8.27 ms | 8.33 ms | median | 489 |
| <a id="format-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>format-rate | 0.984 | 0.98 | 0.988 | mean | 497 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 107 kB | 105 kB | 108 kB | mean | 489 |
| <a id="in-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 106 kB | 105 kB | 108 kB | mean | 489 |
| <a id="in-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 200 B | 200 B | 201 B | mean | 489 |
| <a id="kits-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 489 |
| <a id="lists-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.01 | 1.02 | mean | 489 |
| <a id="rounds-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-offline | 17 | 17 | 17 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.12 | 2.12 | 2.12 | mean | 489 |
| <a id="rounds-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 489 |
| <a id="store-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>test-rate | 0.576 | 0.571 | 0.581 | mean | 863 |
| <a id="verify-bytes-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall | 31.5 ms | 31.5 ms | 31.6 ms | median | 489 |
| <a id="wall-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-keygen | 20.7 ms | 20.7 ms | 20.8 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-offline | 14.4 ms | 14.3 ms | 14.5 ms | median | 489 |
| <a id="wall-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online | 17.1 ms | 17 ms | 17.1 ms | median | 489 |
| <a id="wall-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 17.3 ms | 15.4 ms | 46.3 ms | p90 | 489 |

<a id="t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.594 | 0.591 | 0.597 | mean | 864 |
| <a id="attempts-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.68 | 1.68 | 1.69 | mean | 513 |
| <a id="attempts-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.68 | 1.68 | 1.69 | mean | 513 |
| <a id="bodies-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.27 | 3.26 | 3.28 | mean | 513 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 17.3 kB | 17.3 kB | 17.3 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 33.4 kB | 33.1 kB | 33.7 kB | mean | 513 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 29.1 kB | 28.9 kB | 29.4 kB | mean | 513 |
| <a id="bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 4.24 kB | 4.22 kB | 4.25 kB | mean | 513 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 945 kB | 936 kB | 955 kB | mean | 513 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 944 kB | 935 kB | 953 kB | mean | 513 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.62 kB | 1.61 kB | 1.63 kB | mean | 513 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 17.7 ms | 17.6 ms | 17.7 ms | median | 513 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 3.12 ms | 3.11 ms | 3.13 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2.32 ms | 2.31 ms | 2.32 ms | median | 513 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.3 ms | 15.3 ms | 15.4 ms | median | 513 |
| <a id="cpu-party-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 27.1 ms | 27 ms | 27.2 ms | median | 513 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 18.3 ms | 17.2 ms | 19.4 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 22.2 ms | 22.1 ms | 22.4 ms | median | 513 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.3 ms | 16 ms | 16.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 11.4 ms | 11.3 ms | 11.6 ms | median | 513 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 513 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 11.7 ms | 11.5 ms | 11.8 ms | median | 513 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 513 |
| <a id="format-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.975 | 0.97 | 0.981 | mean | 526 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 94.6 kB | 93.7 kB | 95.5 kB | mean | 513 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 94.4 kB | 93.5 kB | 95.3 kB | mean | 513 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 231 B | 230 B | 233 B | mean | 513 |
| <a id="kits-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.33 | 6.31 | 6.35 | mean | 513 |
| <a id="lists-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.02 | 1.03 | mean | 513 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.14 | 3.13 | 3.15 | mean | 513 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 513 |
| <a id="store-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 400 kB | 400 kB | 400 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.609 | 0.602 | 0.615 | mean | 864 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 102 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 45.9 ms | 45.7 ms | 46 ms | median | 513 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 22.3 ms | 21 ms | 23.6 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 15 ms | 14.9 ms | 15.2 ms | median | 513 |
| <a id="wall-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 30.9 ms | 30.8 ms | 30.9 ms | median | 513 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 29.8 ms | 29.2 ms | 59.5 ms | p90 | 513 |

<a id="t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.566 | 0.559 | 0.573 | mean | 866 |
| <a id="attempts-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.77 | 1.75 | 1.79 | mean | 490 |
| <a id="attempts-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.77 | 1.75 | 1.79 | mean | 490 |
| <a id="bodies-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.35 | 3.31 | 3.39 | mean | 490 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 17.3 kB | 17.3 kB | 17.3 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 34.8 kB | 34.5 kB | 35.2 kB | mean | 490 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 30.5 kB | 30.1 kB | 30.9 kB | mean | 490 |
| <a id="bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 4.34 kB | 4.29 kB | 4.39 kB | mean | 490 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 975 kB | 964 kB | 987 kB | mean | 490 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 974 kB | 962 kB | 985 kB | mean | 490 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 1.66 kB | 1.62 kB | 1.69 kB | mean | 490 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 18 ms | 17.9 ms | 18.2 ms | median | 490 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 3.1 ms | 3.07 ms | 3.13 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 2.36 ms | 2.35 ms | 2.38 ms | median | 490 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15.7 ms | 15.5 ms | 15.8 ms | median | 490 |
| <a id="cpu-party-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 28.1 ms | 28.1 ms | 28.1 ms | median | 490 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 19 ms | 18 ms | 20.1 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 23 ms | 23 ms | 23 ms | median | 490 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 16.7 ms | 16.6 ms | 16.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 12 ms | 11.9 ms | 12.1 ms | median | 490 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 15.8 ms | 15.7 ms | 15.9 ms | median | 490 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 12.3 ms | 12.2 ms | 12.4 ms | median | 490 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 15.8 ms | 15.7 ms | 16 ms | median | 490 |
| <a id="format-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.953 | 0.932 | 0.976 | mean | 514 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 99 kB | 97.9 kB | 100 kB | mean | 490 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 98.8 kB | 97.6 kB | 100 kB | mean | 490 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 237 B | 232 B | 241 B | mean | 490 |
| <a id="kits-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.49 | 6.37 | 6.6 | mean | 490 |
| <a id="lists-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.05 | 1.02 | 1.07 | mean | 490 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.21 | 3.15 | 3.27 | mean | 490 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 490 |
| <a id="store-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 280 kB | 280 kB | 280 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.594 | 0.573 | 0.614 | mean | 866 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 47.2 ms | 47 ms | 47.3 ms | median | 490 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 23.1 ms | 21.9 ms | 24.3 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 15.6 ms | 15.4 ms | 15.7 ms | median | 490 |
| <a id="wall-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 31.6 ms | 31.3 ms | 31.9 ms | median | 490 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 43.6 ms | 29.2 ms | 87.9 ms | p90 | 490 |

<a id="t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = short, streams = aes, keygen = run, guards = all

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>accept | 0.547 | 0.546 | 0.548 | mean | 861 |
| <a id="attempts-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts | 1.83 | 1.83 | 1.83 | mean | 471 |
| <a id="attempts-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.83 | 1.83 | 1.83 | mean | 471 |
| <a id="bodies-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bodies | 3.41 | 3.37 | 3.44 | mean | 471 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 17.9 kB | 17.9 kB | 17.9 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 80.5 kB | 80.5 kB | 80.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-later | 37.3 kB | 37.3 kB | 37.3 kB | mean | 471 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-offline | 32.9 kB | 32.8 kB | 32.9 kB | mean | 471 |
| <a id="bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-online | 4.41 kB | 4.36 kB | 4.45 kB | mean | 471 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.1 MB | 1.1 MB | 1.1 MB | mean | 471 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.1 MB | 1.1 MB | 1.1 MB | mean | 471 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.65 kB | 1.63 kB | 1.66 kB | mean | 471 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 18.5 ms | 18.4 ms | 18.6 ms | median | 471 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 3.41 ms | 3.38 ms | 3.44 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2.53 ms | 2.48 ms | 2.57 ms | median | 471 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 16 ms | 16 ms | 16 ms | median | 471 |
| <a id="cpu-party-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party | 29.2 ms | 29 ms | 29.3 ms | median | 471 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 17.2 ms | 17 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 24.1 ms | 24 ms | 24.3 ms | median | 471 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 16.6 ms | 16.5 ms | 16.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 12.9 ms | 12.7 ms | 13 ms | median | 471 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 16.1 ms | 16.1 ms | 16.1 ms | median | 471 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 13.1 ms | 13 ms | 13.2 ms | median | 471 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 16.1 ms | 16.1 ms | 16.2 ms | median | 471 |
| <a id="format-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>format-rate | 0.965 | 0.959 | 0.971 | mean | 488 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 110 kB | 110 kB | 111 kB | mean | 471 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 110 kB | 110 kB | 110 kB | mean | 471 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 235 B | 233 B | 237 B | mean | 471 |
| <a id="kits-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>kits-used | 6.5 | 6.43 | 6.56 | mean | 471 |
| <a id="lists-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>lists | 1.04 | 1.03 | 1.05 | mean | 471 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-offline | 17 | 17 | 17 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.21 | 3.18 | 3.24 | mean | 471 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 4 | 3 | 8 | p90 | 471 |
| <a id="store-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>store | 121 kB | 121 kB | 121 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>store-pool | 399 kB | 399 kB | 399 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>test-rate | 0.567 | 0.564 | 0.569 | mean | 861 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>verify-time | 99.5 µs | 99.5 µs | 99.6 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall | 48.7 ms | 48.4 ms | 48.9 ms | median | 471 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-keygen | 21.3 ms | 21.2 ms | 21.3 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-offline | 16.5 ms | 16.3 ms | 16.6 ms | median | 471 |
| <a id="wall-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online | 32.2 ms | 32.2 ms | 32.3 ms | median | 471 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 44 ms | 29.5 ms | 88.3 ms | p90 | 471 |

## Settings in the other parts

- <a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named)
- <a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named)
- <a id="t13-n13-f6-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 13, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n13-f6-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t13-n13-f6-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 13, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n13-f6-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 13, f = 6, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 13, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t17-n17-f8-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 17, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n17-f8-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t17-n17-f8-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 17, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n17-f8-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 17, f = 8, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 17, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named)
- <a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named)
- <a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all)
- <a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>[t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named)
- <a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named)
- <a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>[t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = all](frazil-sealed-2.md#t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all)
- <a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>[t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = named](frazil-sealed-2.md#t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named)
