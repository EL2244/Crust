# Measured costs: Frazil with levers

Keys with all levers that their row admits. Batches, lists and first signatures run as in the rows of Frazil. See the [page](../../ideas/test-hidden/frazil.md), [specification](../../specs/frazil.md), [frazil](../../code/frazil).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *levers*: all levers that the row admits, or their letters; *index*: first if bodies wait for a showing, at one round more; *rounds*: the least rounds after the message, with the index last; *width*: positions that one step names; *ahead*: positions whose masks ride on a release; *length*: positions of a list; *slots*: gates that one message carries, with all holders as preparers; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams.

Costs of this design: *store-pool*: the most that a holder has in memory after a batch, with each vector packed.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh frazil levers=all 3-of-3 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil levers=all 3-of-3 3-of-4 5-of-7 7-of-10 9-of-13 rounds=3 index=first width=1 ahead=1 length=6` | measured, 8 | `163f9d9e8d62` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil levers=all 13-of-19` | measured, 8 | `163f9d9e8d62` |

<a id="t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 292 kB | 260 kB | 519 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 167 ms | 167 ms | 168 ms | median | 16 |

<a id="t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 257 kB | 229 kB | 457 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 187 ms | 185 ms | 188 ms | median | 16 |

<a id="t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.554 | 0.534 | 0.573 | mean | 289 |
| <a id="attempts-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.81 | 1.74 | 1.87 | mean | 160 |
| <a id="attempts-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.81 | 1.74 | 1.87 | mean | 160 |
| <a id="bodies-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.32 | 3.18 | 3.46 | mean | 160 |
| <a id="bytes-attempt-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 40.6 kB | 40.6 kB | 40.6 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 93.7 kB | 93.7 kB | 93.7 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 80.4 kB | 78.4 kB | 82.6 kB | mean | 160 |
| <a id="bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 73.1 kB | 71.3 kB | 74.9 kB | mean | 160 |
| <a id="bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 7.38 kB | 7.08 kB | 7.69 kB | mean | 160 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 171 kB | 167 kB | 176 kB | mean | 160 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 171 kB | 167 kB | 175 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 603 B | 590 B | 616 B | mean | 160 |
| <a id="cpu-coordinator-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 8.83 ms | 8.65 ms | 9.01 ms | median | 160 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.4 ms | 1.39 ms | 1.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 555 µs | 546 µs | 563 µs | median | 160 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 8.28 ms | 8.11 ms | 8.45 ms | median | 160 |
| <a id="cpu-party-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 34.1 ms | 33.6 ms | 34.6 ms | median | 160 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 16 ms | 15.7 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 33.2 ms | 32.7 ms | 33.8 ms | median | 160 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 15.7 ms | 15.4 ms | 15.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 25.1 ms | 24.7 ms | 25.5 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 8.11 ms | 7.94 ms | 8.28 ms | median | 160 |
| <a id="cpu-party-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 26 ms | 25.6 ms | 26.4 ms | median | 160 |
| <a id="cpu-party-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 8.12 ms | 7.95 ms | 8.29 ms | median | 160 |
| <a id="format-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.988 | 0.975 | 1 | mean | 162 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 57.1 kB | 55.7 kB | 58.6 kB | mean | 160 |
| <a id="in-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 56.9 kB | 55.5 kB | 58.4 kB | mean | 160 |
| <a id="in-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 201 B | 197 B | 205 B | mean | 160 |
| <a id="kits-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 160 |
| <a id="lists-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.02 | 1 | 1.04 | mean | 160 |
| <a id="rounds-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 101 | 101 | 101 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.12 | 2.06 | 2.19 | mean | 160 |
| <a id="rounds-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 2 | 2 | 6 | p90 | 160 |
| <a id="store-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 28.8 kB | 28.8 kB | 28.8 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 301 kB | 301 kB | 301 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.561 | 0.548 | 0.573 | mean | 289 |
| <a id="verify-bytes-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 43.3 ms | 42.6 ms | 44 ms | median | 160 |
| <a id="wall-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 17.5 ms | 17.2 ms | 17.8 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 26.9 ms | 26.5 ms | 27.3 ms | median | 160 |
| <a id="wall-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 16.4 ms | 16.1 ms | 16.7 ms | median | 160 |
| <a id="wall-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 15.2 ms | 14.8 ms | 59.1 ms | p90 | 160 |

<a id="t3-n3-f1-rounds3-width1-ahead1-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 1, ahead = 1, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds3-width1-ahead1-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>bytes-first | 253 kB | 225 kB | 448 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds3-width1-ahead1-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>wall-first | 186 ms | 182 ms | 189 ms | median | 16 |

<a id="t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 1, ahead = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>accept | 0.549 | 0.514 | 0.585 | mean | 277 |
| <a id="attempts-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts | 1.82 | 1.71 | 1.95 | mean | 152 |
| <a id="attempts-used-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts-used | 1.82 | 1.71 | 1.95 | mean | 152 |
| <a id="bodies-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bodies | 1.82 | 1.71 | 1.95 | mean | 152 |
| <a id="bytes-attempt-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-attempt | 31.6 kB | 31.6 kB | 31.6 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-keygen | 93.7 kB | 93.7 kB | 93.7 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-later | 62.3 kB | 60 kB | 64.8 kB | mean | 152 |
| <a id="bytes-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-offline | 59.9 kB | 57.6 kB | 62.3 kB | mean | 152 |
| <a id="bytes-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-online | 2.41 kB | 2.37 kB | 2.45 kB | mean | 152 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-later | 179 kB | 172 kB | 186 kB | mean | 152 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-offline | 178 kB | 171 kB | 185 kB | mean | 152 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-online | 656 B | 642 B | 671 B | mean | 152 |
| <a id="cpu-coordinator-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator | 7.64 ms | 7.47 ms | 7.81 ms | median | 152 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-keygen | 1.39 ms | 1.39 ms | 1.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-offline | 659 µs | 644 µs | 675 µs | median | 152 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-online | 6.98 ms | 6.83 ms | 7.14 ms | median | 152 |
| <a id="cpu-party-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party | 34.8 ms | 34.3 ms | 35.3 ms | median | 152 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-keygen | 15.7 ms | 15.6 ms | 15.7 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean | 34.3 ms | 33.7 ms | 34.9 ms | median | 152 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-keygen | 15.3 ms | 15.3 ms | 15.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-offline | 27.3 ms | 26.9 ms | 27.7 ms | median | 152 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-online | 6.97 ms | 6.82 ms | 7.12 ms | median | 152 |
| <a id="cpu-party-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-offline | 27.8 ms | 27.5 ms | 28.2 ms | median | 152 |
| <a id="cpu-party-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-online | 7 ms | 6.84 ms | 7.15 ms | median | 152 |
| <a id="format-rate-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>format-rate | 0.968 | 0.961 | 0.975 | mean | 157 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-later | 59.5 kB | 57.3 kB | 62 kB | mean | 152 |
| <a id="in-bytes-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-offline | 59.3 kB | 57.1 kB | 61.8 kB | mean | 152 |
| <a id="in-bytes-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-online | 219 B | 214 B | 224 B | mean | 152 |
| <a id="kits-used-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>kits-used | 2.84 | 2.72 | 2.97 | mean | 152 |
| <a id="lists-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>lists | 1.04 | 1.03 | 1.05 | mean | 152 |
| <a id="rounds-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-offline | 101 | 101 | 101 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online | 4.93 | 4.78 | 5.1 | mean | 152 |
| <a id="rounds-online-p90-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online-p90 | 7 | 4 | 13 | p90 | 152 |
| <a id="store-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store | 28.8 kB | 28.8 kB | 28.8 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store-pool | 311 kB | 311 kB | 311 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>test-rate | 0.567 | 0.535 | 0.6 | mean | 277 |
| <a id="verify-bytes-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall | 43 ms | 42.3 ms | 43.7 ms | median | 152 |
| <a id="wall-keygen-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-keygen | 17.2 ms | 17.2 ms | 17.3 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-offline | 29 ms | 28.6 ms | 29.3 ms | median | 152 |
| <a id="wall-online-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online | 14 ms | 13.7 ms | 14.3 ms | median | 152 |
| <a id="wall-online-p90-t3-n3-f1-rounds3-width1-ahead1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online-p90 | 19.7 ms | 10.1 ms | 43.7 ms | p90 | 152 |

<a id="t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.573 | 0.534 | 0.613 | mean | 288 |
| <a id="attempts-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.75 | 1.63 | 1.87 | mean | 165 |
| <a id="attempts-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.75 | 1.63 | 1.87 | mean | 165 |
| <a id="bodies-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.25 | 3.17 | 3.35 | mean | 165 |
| <a id="bytes-attempt-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 31.9 kB | 31.9 kB | 31.9 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 93.7 kB | 93.7 kB | 93.7 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 62.3 kB | 59.3 kB | 65.7 kB | mean | 165 |
| <a id="bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 55.7 kB | 52.9 kB | 58.9 kB | mean | 165 |
| <a id="bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 6.58 kB | 6.42 kB | 6.76 kB | mean | 165 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 166 kB | 158 kB | 176 kB | mean | 165 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 166 kB | 157 kB | 175 kB | mean | 165 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 681 B | 680 B | 682 B | mean | 165 |
| <a id="cpu-coordinator-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 15.7 ms | 15.6 ms | 15.8 ms | median | 165 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.38 ms | 1.38 ms | 1.38 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 618 µs | 603 µs | 633 µs | median | 165 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.1 ms | 15 ms | 15.2 ms | median | 165 |
| <a id="cpu-party-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 40.7 ms | 40 ms | 41.4 ms | median | 165 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 15.6 ms | 15.6 ms | 15.6 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 40.1 ms | 39.3 ms | 40.8 ms | median | 165 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 15.3 ms | 15.3 ms | 15.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 24.9 ms | 24.3 ms | 25.6 ms | median | 165 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 15.1 ms | 15 ms | 15.2 ms | median | 165 |
| <a id="cpu-party-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 25.6 ms | 25 ms | 26.2 ms | median | 165 |
| <a id="cpu-party-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 15.1 ms | 15 ms | 15.2 ms | median | 165 |
| <a id="format-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.994 | 0.989 | 1 | mean | 166 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 55.4 kB | 52.6 kB | 58.6 kB | mean | 165 |
| <a id="in-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 55.2 kB | 52.4 kB | 58.4 kB | mean | 165 |
| <a id="in-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 227 B | 227 B | 227 B | mean | 165 |
| <a id="kits-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.27 | 6.21 | 6.35 | mean | 165 |
| <a id="lists-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.01 | 1 | 1.01 | mean | 165 |
| <a id="rounds-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 101 | 101 | 101 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.1 | 3.08 | 3.12 | mean | 165 |
| <a id="rounds-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 165 |
| <a id="store-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 28.8 kB | 28.8 kB | 28.8 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 283 kB | 283 kB | 283 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.576 | 0.534 | 0.62 | mean | 288 |
| <a id="verify-bytes-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 57 ms | 56.2 ms | 57.9 ms | median | 165 |
| <a id="wall-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 17.1 ms | 17 ms | 17.1 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 26.8 ms | 26.1 ms | 27.5 ms | median | 165 |
| <a id="wall-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 30.2 ms | 30.1 ms | 30.4 ms | median | 165 |
| <a id="wall-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 29.3 ms | 28.9 ms | 57.8 ms | p90 | 165 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 167 kB | 157 kB | 305 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 43 ms | 42.3 ms | 43.7 ms | median | 16 |

<a id="t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 137 kB | 129 kB | 258 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 59.5 ms | 57 ms | 60.8 ms | median | 16 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.539 | 0.521 | 0.558 | mean | 862 |
| <a id="attempts-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.85 | 1.79 | 1.92 | mean | 465 |
| <a id="attempts-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.85 | 1.79 | 1.92 | mean | 465 |
| <a id="bodies-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.44 | 3.36 | 3.52 | mean | 465 |
| <a id="bytes-attempt-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 26 kB | 26 kB | 26 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 56 kB | 54.2 kB | 58.1 kB | mean | 465 |
| <a id="bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 48.4 kB | 46.7 kB | 50.2 kB | mean | 465 |
| <a id="bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 7.64 kB | 7.47 kB | 7.82 kB | mean | 465 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 266 kB | 257 kB | 276 kB | mean | 465 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 266 kB | 256 kB | 276 kB | mean | 465 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 606 B | 601 B | 611 B | mean | 465 |
| <a id="cpu-coordinator-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 9.49 ms | 9.39 ms | 9.59 ms | median | 465 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.34 ms | 1.33 ms | 1.36 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 910 µs | 898 µs | 923 µs | median | 465 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 8.58 ms | 8.49 ms | 8.66 ms | median | 465 |
| <a id="cpu-party-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 15.2 ms | 15 ms | 15.4 ms | median | 465 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 9.11 ms | 8.87 ms | 9.36 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 13 ms | 12.9 ms | 13.2 ms | median | 465 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 8.81 ms | 8.57 ms | 9.05 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 6.71 ms | 6.62 ms | 6.81 ms | median | 465 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 8.4 ms | 8.31 ms | 8.49 ms | median | 465 |
| <a id="cpu-party-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 6.81 ms | 6.71 ms | 6.9 ms | median | 465 |
| <a id="cpu-party-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 8.42 ms | 8.32 ms | 8.51 ms | median | 465 |
| <a id="format-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.977 | 0.97 | 0.984 | mean | 476 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 66.6 kB | 64.3 kB | 69.1 kB | mean | 465 |
| <a id="in-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 66.4 kB | 64.1 kB | 68.9 kB | mean | 465 |
| <a id="in-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 202 B | 200 B | 204 B | mean | 465 |
| <a id="kits-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 465 |
| <a id="lists-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.02 | 1.02 | 1.03 | mean | 465 |
| <a id="rounds-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 92 | 92 | 92 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.17 | 2.14 | 2.21 | mean | 465 |
| <a id="rounds-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 465 |
| <a id="store-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 64.2 kB | 64.2 kB | 64.2 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.552 | 0.537 | 0.567 | mean | 862 |
| <a id="verify-bytes-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 99.8 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 24.9 ms | 24.7 ms | 25.2 ms | median | 465 |
| <a id="wall-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 10.6 ms | 10.3 ms | 10.8 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 7.94 ms | 7.86 ms | 8.02 ms | median | 465 |
| <a id="wall-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 17 ms | 16.8 ms | 17.2 ms | median | 465 |
| <a id="wall-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 29.5 ms | 14.8 ms | 60 ms | p90 | 465 |

<a id="t3-n4-f1-rounds3-width1-ahead1-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 1, ahead = 1, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds3-width1-ahead1-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>bytes-first | 141 kB | 125 kB | 249 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds3-width1-ahead1-length3-batch3-slots2-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>wall-first | 57.4 ms | 55.9 ms | 60.2 ms | median | 16 |

<a id="t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 1, ahead = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>accept | 0.585 | 0.545 | 0.625 | mean | 852 |
| <a id="attempts-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts | 1.71 | 1.6 | 1.83 | mean | 498 |
| <a id="attempts-used-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts-used | 1.71 | 1.6 | 1.83 | mean | 498 |
| <a id="bodies-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bodies | 1.71 | 1.6 | 1.83 | mean | 498 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-attempt | 18.6 kB | 18.6 kB | 18.6 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-later | 34.7 kB | 33 kB | 36.7 kB | mean | 498 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-offline | 32.3 kB | 30.6 kB | 34.3 kB | mean | 498 |
| <a id="bytes-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-online | 2.37 kB | 2.33 kB | 2.42 kB | mean | 498 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-later | 247 kB | 233 kB | 261 kB | mean | 498 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-offline | 246 kB | 233 kB | 261 kB | mean | 498 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-online | 644 B | 632 B | 657 B | mean | 498 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator | 7.79 ms | 7.6 ms | 7.97 ms | median | 498 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-keygen | 1.51 ms | 1.5 ms | 1.53 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-offline | 1.03 ms | 1 ms | 1.07 ms | median | 498 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-online | 6.75 ms | 6.6 ms | 6.9 ms | median | 498 |
| <a id="cpu-party-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party | 13.2 ms | 12.8 ms | 13.6 ms | median | 498 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-keygen | 10.3 ms | 10.3 ms | 10.4 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean | 11.5 ms | 11.2 ms | 11.8 ms | median | 498 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-keygen | 9.71 ms | 9.64 ms | 9.77 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-offline | 6.44 ms | 6.23 ms | 6.64 ms | median | 498 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-online | 6.74 ms | 6.58 ms | 6.91 ms | median | 498 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-offline | 6.5 ms | 6.28 ms | 6.72 ms | median | 498 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-online | 6.75 ms | 6.59 ms | 6.92 ms | median | 498 |
| <a id="format-rate-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>format-rate | 0.976 | 0.967 | 0.985 | mean | 510 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-later | 61.7 kB | 58.4 kB | 65.4 kB | mean | 498 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-offline | 61.5 kB | 58.2 kB | 65.1 kB | mean | 498 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-online | 215 B | 211 B | 219 B | mean | 498 |
| <a id="kits-used-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>kits-used | 2.73 | 2.61 | 2.87 | mean | 498 |
| <a id="lists-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>lists | 1.03 | 1.02 | 1.04 | mean | 498 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-offline | 92 | 92 | 92 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online | 4.79 | 4.65 | 4.94 | mean | 498 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online-p90 | 6 | 4 | 13 | p90 | 498 |
| <a id="store-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store | 64.2 kB | 64.2 kB | 64.2 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store-pool | 452 kB | 452 kB | 452 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>test-rate | 0.599 | 0.564 | 0.634 | mean | 852 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-time | 99.8 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall | 21.4 ms | 20.8 ms | 22 ms | median | 498 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-keygen | 12 ms | 11.9 ms | 12.2 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-offline | 7.83 ms | 7.58 ms | 8.09 ms | median | 498 |
| <a id="wall-online-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online | 13.6 ms | 13.3 ms | 13.9 ms | median | 498 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width1-ahead1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online-p90 | 19.8 ms | 10.1 ms | 44.6 ms | p90 | 498 |

<a id="t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.597 | 0.559 | 0.634 | mean | 865 |
| <a id="attempts-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.68 | 1.58 | 1.79 | mean | 516 |
| <a id="attempts-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.68 | 1.58 | 1.79 | mean | 516 |
| <a id="bodies-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.27 | 3.23 | 3.31 | mean | 516 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 18.8 kB | 18.8 kB | 18.8 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 38.1 kB | 36.2 kB | 40.2 kB | mean | 516 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 31.5 kB | 29.7 kB | 33.6 kB | mean | 516 |
| <a id="bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 6.61 kB | 6.53 kB | 6.69 kB | mean | 516 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 240 kB | 226 kB | 256 kB | mean | 516 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 240 kB | 226 kB | 255 kB | mean | 516 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 690 B | 686 B | 694 B | mean | 516 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 16.1 ms | 16 ms | 16.2 ms | median | 516 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.43 ms | 1.43 ms | 1.44 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 994 µs | 961 µs | 1.03 ms | median | 516 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.1 ms | 15 ms | 15.1 ms | median | 516 |
| <a id="cpu-party-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 21.3 ms | 21 ms | 21.5 ms | median | 516 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 10.1 ms | 10.1 ms | 10.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 17.4 ms | 17.1 ms | 17.7 ms | median | 516 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 9.57 ms | 9.55 ms | 9.59 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 6.08 ms | 5.85 ms | 6.32 ms | median | 516 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 15.1 ms | 15 ms | 15.2 ms | median | 516 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 6.17 ms | 5.96 ms | 6.38 ms | median | 516 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 15.1 ms | 15.1 ms | 15.2 ms | median | 516 |
| <a id="format-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.983 | 0.976 | 0.989 | mean | 525 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 60.1 kB | 56.7 kB | 64 kB | mean | 516 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 59.9 kB | 56.4 kB | 63.8 kB | mean | 516 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 230 B | 229 B | 231 B | mean | 516 |
| <a id="kits-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.28 | 6.24 | 6.33 | mean | 516 |
| <a id="lists-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.02 | 1.01 | 1.02 | mean | 516 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 92 | 92 | 92 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.12 | 3.1 | 3.15 | mean | 516 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 516 |
| <a id="store-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 64.2 kB | 64.2 kB | 64.2 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 468 kB | 468 kB | 468 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.607 | 0.573 | 0.641 | mean | 865 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 37.6 ms | 37.2 ms | 38 ms | median | 516 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 11.7 ms | 11.6 ms | 11.7 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 7.37 ms | 7.1 ms | 7.64 ms | median | 516 |
| <a id="wall-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 30.2 ms | 30.1 ms | 30.3 ms | median | 516 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 29.2 ms | 28.8 ms | 72.2 ms | p90 | 516 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 127 kB | 99.2 kB | 196 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 52.7 ms | 52.1 ms | 68.7 ms | median | 16 |

<a id="t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 72.8 kB | 72.6 kB | 75.8 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 77.5 ms | 72.7 ms | 80.8 ms | median | 16 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.536 | 0.525 | 0.548 | mean | 867 |
| <a id="attempts-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.86 | 1.82 | 1.9 | mean | 465 |
| <a id="attempts-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.86 | 1.82 | 1.9 | mean | 465 |
| <a id="bodies-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.43 | 3.42 | 3.44 | mean | 465 |
| <a id="bytes-attempt-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 22.5 kB | 22.5 kB | 22.5 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 47.9 kB | 47.7 kB | 48.2 kB | mean | 465 |
| <a id="bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 41.8 kB | 41.5 kB | 42 kB | mean | 465 |
| <a id="bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 6.15 kB | 6.13 kB | 6.16 kB | mean | 465 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 561 kB | 558 kB | 565 kB | mean | 465 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 560 kB | 557 kB | 564 kB | mean | 465 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 1.02 kB | 1.02 kB | 1.02 kB | mean | 465 |
| <a id="cpu-coordinator-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 10.2 ms | 10.2 ms | 10.2 ms | median | 465 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.82 ms | 1.81 ms | 1.82 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 1.42 ms | 1.41 ms | 1.43 ms | median | 465 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 8.78 ms | 8.77 ms | 8.79 ms | median | 465 |
| <a id="cpu-party-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 17.6 ms | 17.6 ms | 17.7 ms | median | 465 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 11.8 ms | 11.6 ms | 12 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 15 ms | 15 ms | 15 ms | median | 465 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 11.2 ms | 11 ms | 11.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 8.96 ms | 8.93 ms | 9 ms | median | 465 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 8.42 ms | 8.4 ms | 8.43 ms | median | 465 |
| <a id="cpu-party-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 9.23 ms | 9.2 ms | 9.26 ms | median | 465 |
| <a id="cpu-party-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 8.45 ms | 8.44 ms | 8.46 ms | median | 465 |
| <a id="format-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.973 | 0.967 | 0.979 | mean | 478 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 80.2 kB | 79.7 kB | 80.8 kB | mean | 465 |
| <a id="in-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 80 kB | 79.5 kB | 80.6 kB | mean | 465 |
| <a id="in-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 204 B | 203 B | 204 B | mean | 465 |
| <a id="kits-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 465 |
| <a id="lists-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.03 | 1.03 | 1.03 | mean | 465 |
| <a id="rounds-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.17 | 2.17 | 2.18 | mean | 465 |
| <a id="rounds-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 465 |
| <a id="store-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 93.9 kB | 93.9 kB | 93.9 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 430 kB | 430 kB | 430 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.551 | 0.543 | 0.56 | mean | 867 |
| <a id="verify-bytes-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 28.2 ms | 28.2 ms | 28.2 ms | median | 465 |
| <a id="wall-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 13.7 ms | 13.5 ms | 13.9 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 10.9 ms | 10.9 ms | 11 ms | median | 465 |
| <a id="wall-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 17.2 ms | 17.2 ms | 17.3 ms | median | 465 |
| <a id="wall-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 30.1 ms | 15.1 ms | 60.7 ms | p90 | 465 |

<a id="t5-n7-f2-rounds3-width1-ahead1-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 1, ahead = 1, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds3-width1-ahead1-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>bytes-first | 74.2 kB | 69.7 kB | 139 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds3-width1-ahead1-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>wall-first | 77 ms | 75 ms | 80.8 ms | median | 16 |

<a id="t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 1, ahead = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>accept | 0.569 | 0.552 | 0.585 | mean | 853 |
| <a id="attempts-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts | 1.76 | 1.71 | 1.81 | mean | 485 |
| <a id="attempts-used-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts-used | 1.76 | 1.71 | 1.81 | mean | 485 |
| <a id="bodies-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bodies | 1.76 | 1.71 | 1.81 | mean | 485 |
| <a id="bytes-attempt-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-attempt | 15.5 kB | 15.5 kB | 15.5 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-later | 29.7 kB | 28.8 kB | 30.6 kB | mean | 485 |
| <a id="bytes-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-offline | 27.7 kB | 26.8 kB | 28.6 kB | mean | 485 |
| <a id="bytes-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-online | 2 kB | 2 kB | 2 kB | mean | 485 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-later | 535 kB | 519 kB | 552 kB | mean | 485 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-offline | 534 kB | 518 kB | 551 kB | mean | 485 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-online | 1.08 kB | 1.08 kB | 1.09 kB | mean | 485 |
| <a id="cpu-coordinator-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator | 8.55 ms | 8.48 ms | 8.61 ms | median | 485 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-keygen | 1.78 ms | 1.78 ms | 1.78 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-offline | 1.65 ms | 1.63 ms | 1.66 ms | median | 485 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-online | 6.9 ms | 6.85 ms | 6.95 ms | median | 485 |
| <a id="cpu-party-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party | 15.9 ms | 15.7 ms | 16.1 ms | median | 485 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-keygen | 12.2 ms | 12.2 ms | 12.3 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean | 13.8 ms | 13.6 ms | 14 ms | median | 485 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-keygen | 11.7 ms | 11.7 ms | 11.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-offline | 8.85 ms | 8.66 ms | 9.03 ms | median | 485 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-online | 6.9 ms | 6.85 ms | 6.95 ms | median | 485 |
| <a id="cpu-party-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-offline | 9.03 ms | 8.87 ms | 9.19 ms | median | 485 |
| <a id="cpu-party-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-online | 6.93 ms | 6.88 ms | 6.98 ms | median | 485 |
| <a id="format-rate-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>format-rate | 0.978 | 0.969 | 0.987 | mean | 496 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-later | 76.4 kB | 74.2 kB | 78.9 kB | mean | 485 |
| <a id="in-bytes-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-offline | 76.2 kB | 73.9 kB | 78.7 kB | mean | 485 |
| <a id="in-bytes-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-online | 217 B | 216 B | 217 B | mean | 485 |
| <a id="kits-used-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>kits-used | 2.78 | 2.74 | 2.83 | mean | 485 |
| <a id="lists-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>lists | 1.04 | 1.03 | 1.04 | mean | 485 |
| <a id="rounds-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online | 4.85 | 4.83 | 4.88 | mean | 485 |
| <a id="rounds-online-p90-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online-p90 | 7 | 4 | 15 | p90 | 485 |
| <a id="store-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store | 93.9 kB | 93.9 kB | 93.9 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store-pool | 409 kB | 409 kB | 409 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>test-rate | 0.581 | 0.559 | 0.604 | mean | 853 |
| <a id="verify-bytes-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall | 25.2 ms | 24.9 ms | 25.5 ms | median | 485 |
| <a id="wall-keygen-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-keygen | 14.2 ms | 14.2 ms | 14.2 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-offline | 11.2 ms | 11 ms | 11.4 ms | median | 485 |
| <a id="wall-online-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online | 14 ms | 13.9 ms | 14 ms | median | 485 |
| <a id="wall-online-p90-t5-n7-f2-rounds3-width1-ahead1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online-p90 | 22.9 ms | 10.2 ms | 54.9 ms | p90 | 485 |

<a id="t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.589 | 0.577 | 0.601 | mean | 854 |
| <a id="attempts-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.7 | 1.66 | 1.73 | mean | 503 |
| <a id="attempts-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.7 | 1.66 | 1.73 | mean | 503 |
| <a id="bodies-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.29 | 3.29 | 3.29 | mean | 503 |
| <a id="bytes-attempt-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 15.6 kB | 15.6 kB | 15.6 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 31.8 kB | 31.4 kB | 32.3 kB | mean | 503 |
| <a id="bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 26.9 kB | 26.4 kB | 27.4 kB | mean | 503 |
| <a id="bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 4.96 kB | 4.96 kB | 4.97 kB | mean | 503 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 520 kB | 511 kB | 529 kB | mean | 503 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 518 kB | 509 kB | 528 kB | mean | 503 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 1.17 kB | 1.15 kB | 1.18 kB | mean | 503 |
| <a id="cpu-coordinator-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 17 ms | 17 ms | 17 ms | median | 503 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 1.82 ms | 1.78 ms | 1.86 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 1.58 ms | 1.56 ms | 1.59 ms | median | 503 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 503 |
| <a id="cpu-party-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 24.1 ms | 24.1 ms | 24.1 ms | median | 503 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 12.2 ms | 12.2 ms | 12.3 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 19.5 ms | 19.5 ms | 19.6 ms | median | 503 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 11.7 ms | 11.7 ms | 11.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 8.52 ms | 8.45 ms | 8.6 ms | median | 503 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 503 |
| <a id="cpu-party-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 8.69 ms | 8.62 ms | 8.76 ms | median | 503 |
| <a id="cpu-party-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 15.5 ms | 15.4 ms | 15.5 ms | median | 503 |
| <a id="format-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.967 | 0.959 | 0.976 | mean | 520 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 74.3 kB | 73 kB | 75.6 kB | mean | 503 |
| <a id="in-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 74.1 kB | 72.8 kB | 75.4 kB | mean | 503 |
| <a id="in-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 233 B | 231 B | 235 B | mean | 503 |
| <a id="kits-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.39 | 6.35 | 6.42 | mean | 503 |
| <a id="lists-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.03 | 1.02 | 1.04 | mean | 503 |
| <a id="rounds-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.17 | 3.15 | 3.18 | mean | 503 |
| <a id="rounds-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 503 |
| <a id="store-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 93.9 kB | 93.9 kB | 93.9 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.609 | 0.591 | 0.627 | mean | 854 |
| <a id="verify-bytes-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 41.7 ms | 41.7 ms | 41.7 ms | median | 503 |
| <a id="wall-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 14.1 ms | 14.1 ms | 14.2 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 10.8 ms | 10.7 ms | 10.9 ms | median | 503 |
| <a id="wall-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 30.9 ms | 30.8 ms | 31 ms | median | 503 |
| <a id="wall-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 29.4 ms | 29 ms | 86.8 ms | p90 | 503 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 116 kB | 106 kB | 207 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 63.2 ms | 63 ms | 63.4 ms | median | 16 |

<a id="t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 83.6 kB | 74.3 kB | 149 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 97.2 ms | 93.3 ms | 99.9 ms | median | 16 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.515 | 0.483 | 0.547 | mean | 866 |
| <a id="attempts-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.94 | 1.83 | 2.07 | mean | 446 |
| <a id="attempts-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.94 | 1.83 | 2.07 | mean | 446 |
| <a id="bodies-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.41 | 3.37 | 3.46 | mean | 446 |
| <a id="bytes-attempt-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 20.3 kB | 20.3 kB | 20.3 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 45 kB | 42.6 kB | 47.7 kB | mean | 446 |
| <a id="bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 39.3 kB | 36.9 kB | 41.9 kB | mean | 446 |
| <a id="bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 5.7 kB | 5.63 kB | 5.77 kB | mean | 446 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 837 kB | 787 kB | 892 kB | mean | 446 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 835 kB | 786 kB | 891 kB | mean | 446 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 1.42 kB | 1.41 kB | 1.43 kB | mean | 446 |
| <a id="cpu-coordinator-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 11 ms | 10.9 ms | 11.1 ms | median | 446 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 2.29 ms | 2.28 ms | 2.3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 1.9 ms | 1.85 ms | 1.95 ms | median | 446 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 9.1 ms | 9.02 ms | 9.19 ms | median | 446 |
| <a id="cpu-party-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 20.8 ms | 20.3 ms | 21.2 ms | median | 446 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 16.9 ms | 16.9 ms | 16.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 18 ms | 17.5 ms | 18.4 ms | median | 446 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 16.3 ms | 16.3 ms | 16.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 12 ms | 11.6 ms | 12.4 ms | median | 446 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 8.51 ms | 8.45 ms | 8.57 ms | median | 446 |
| <a id="cpu-party-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 12.2 ms | 11.8 ms | 12.6 ms | median | 446 |
| <a id="cpu-party-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 8.55 ms | 8.49 ms | 8.61 ms | median | 446 |
| <a id="format-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.974 | 0.967 | 0.981 | mean | 458 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 83.7 kB | 78.8 kB | 89.3 kB | mean | 446 |
| <a id="in-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 83.5 kB | 78.6 kB | 89.1 kB | mean | 446 |
| <a id="in-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 202 B | 201 B | 204 B | mean | 446 |
| <a id="kits-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 446 |
| <a id="lists-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.03 | 1.02 | 1.03 | mean | 446 |
| <a id="rounds-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.16 | 2.16 | 2.17 | mean | 446 |
| <a id="rounds-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 446 |
| <a id="store-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 126 kB | 126 kB | 126 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.529 | 0.492 | 0.566 | mean | 866 |
| <a id="verify-bytes-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 32.4 ms | 31.8 ms | 33 ms | median | 446 |
| <a id="wall-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 19.7 ms | 19.7 ms | 19.7 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 14.8 ms | 14.3 ms | 15.2 ms | median | 446 |
| <a id="wall-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 17.7 ms | 17.5 ms | 17.8 ms | median | 446 |
| <a id="wall-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 30.8 ms | 15.5 ms | 47.8 ms | p90 | 446 |

<a id="t7-n10-f3-rounds3-width1-ahead1-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 1, ahead = 1, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds3-width1-ahead1-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>bytes-first | 81 kB | 72 kB | 143 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds3-width1-ahead1-length3-batch3-slots4-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>wall-first | 93.9 ms | 90.6 ms | 96.5 ms | median | 16 |

<a id="t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 1, ahead = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>accept | 0.574 | 0.549 | 0.598 | mean | 854 |
| <a id="attempts-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts | 1.74 | 1.67 | 1.82 | mean | 490 |
| <a id="attempts-used-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts-used | 1.74 | 1.67 | 1.82 | mean | 490 |
| <a id="bodies-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bodies | 1.74 | 1.67 | 1.82 | mean | 490 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-attempt | 12.3 kB | 12.3 kB | 12.3 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-later | 23.7 kB | 22.7 kB | 24.7 kB | mean | 490 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-offline | 21.7 kB | 20.8 kB | 22.8 kB | mean | 490 |
| <a id="bytes-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-online | 1.93 kB | 1.89 kB | 1.97 kB | mean | 490 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-later | 756 kB | 724 kB | 791 kB | mean | 490 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-offline | 754 kB | 722 kB | 790 kB | mean | 490 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-online | 1.52 kB | 1.49 kB | 1.54 kB | mean | 490 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator | 9.15 ms | 9.01 ms | 9.28 ms | median | 490 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-keygen | 2.29 ms | 2.24 ms | 2.33 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-offline | 2.13 ms | 2.1 ms | 2.17 ms | median | 490 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-online | 7.01 ms | 6.92 ms | 7.11 ms | median | 490 |
| <a id="cpu-party-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party | 18.9 ms | 18.5 ms | 19.3 ms | median | 490 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-keygen | 16.9 ms | 16.8 ms | 17 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean | 16.4 ms | 16 ms | 16.8 ms | median | 490 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-keygen | 16.5 ms | 16.4 ms | 16.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-offline | 11.4 ms | 11 ms | 11.7 ms | median | 490 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-online | 7.2 ms | 7.08 ms | 7.31 ms | median | 490 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-offline | 11.7 ms | 11.4 ms | 12 ms | median | 490 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-online | 7.28 ms | 7.16 ms | 7.39 ms | median | 490 |
| <a id="format-rate-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>format-rate | 0.97 | 0.959 | 0.981 | mean | 505 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-later | 75.7 kB | 72.4 kB | 79.2 kB | mean | 490 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-offline | 75.4 kB | 72.2 kB | 79 kB | mean | 490 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-online | 216 B | 213 B | 220 B | mean | 490 |
| <a id="kits-used-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>kits-used | 2.77 | 2.69 | 2.85 | mean | 490 |
| <a id="lists-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>lists | 1.03 | 1.02 | 1.05 | mean | 490 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online | 4.84 | 4.74 | 4.96 | mean | 490 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online-p90 | 7 | 4 | 12 | p90 | 490 |
| <a id="store-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store | 126 kB | 126 kB | 126 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store-pool | 386 kB | 386 kB | 386 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>test-rate | 0.591 | 0.573 | 0.61 | mean | 854 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-time | 99.8 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall | 29.4 ms | 28.7 ms | 30 ms | median | 490 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-keygen | 20.1 ms | 20 ms | 20.3 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-offline | 14.8 ms | 14.4 ms | 15.3 ms | median | 490 |
| <a id="wall-online-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online | 14.5 ms | 14.3 ms | 14.7 ms | median | 490 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width1-ahead1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online-p90 | 22.4 ms | 10.6 ms | 42.2 ms | p90 | 490 |

<a id="t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.544 | 0.542 | 0.546 | mean | 860 |
| <a id="attempts-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.84 | 1.83 | 1.84 | mean | 468 |
| <a id="attempts-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.84 | 1.83 | 1.84 | mean | 468 |
| <a id="bodies-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.4 | 3.39 | 3.41 | mean | 468 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 12.4 kB | 12.4 kB | 12.4 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 27.3 kB | 27 kB | 27.6 kB | mean | 468 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 22.9 kB | 22.6 kB | 23.2 kB | mean | 468 |
| <a id="bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 4.39 kB | 4.38 kB | 4.4 kB | mean | 468 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 797 kB | 787 kB | 808 kB | mean | 468 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 796 kB | 786 kB | 806 kB | mean | 468 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 1.64 kB | 1.63 kB | 1.65 kB | mean | 468 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 18 ms | 17.9 ms | 18 ms | median | 468 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 2.26 ms | 2.25 ms | 2.27 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 2.19 ms | 2.19 ms | 2.19 ms | median | 468 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.8 ms | 15.7 ms | 15.9 ms | median | 468 |
| <a id="cpu-party-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 28 ms | 27.9 ms | 28 ms | median | 468 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 19.7 ms | 18.2 ms | 21.1 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 23 ms | 22.9 ms | 23 ms | median | 468 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 16.6 ms | 16.3 ms | 16.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 11.9 ms | 11.9 ms | 11.9 ms | median | 468 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 15.8 ms | 15.8 ms | 15.9 ms | median | 468 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 12.1 ms | 12.1 ms | 12.1 ms | median | 468 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 15.9 ms | 15.8 ms | 15.9 ms | median | 468 |
| <a id="format-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.969 | 0.963 | 0.975 | mean | 483 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 79.8 kB | 78.8 kB | 80.8 kB | mean | 468 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 79.6 kB | 78.6 kB | 80.6 kB | mean | 468 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 234 B | 232 B | 235 B | mean | 468 |
| <a id="kits-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.48 | 6.44 | 6.52 | mean | 468 |
| <a id="lists-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.03 | 1.03 | 1.04 | mean | 468 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.2 | 3.18 | 3.21 | mean | 468 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 468 |
| <a id="store-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 126 kB | 126 kB | 126 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 399 kB | 399 kB | 399 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.562 | 0.556 | 0.567 | mean | 860 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 99.7 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 47.1 ms | 46.9 ms | 47.3 ms | median | 468 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 22.7 ms | 20.9 ms | 24.6 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 15.3 ms | 15.3 ms | 15.4 ms | median | 468 |
| <a id="wall-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 31.8 ms | 31.6 ms | 31.9 ms | median | 468 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 44 ms | 29.4 ms | 73.9 ms | p90 | 468 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 135 kB | 112 kB | 220 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 135 ms | 134 ms | 140 ms | median | 16 |

<a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 100 kB | 76.7 kB | 151 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 196 ms | 193 ms | 305 ms | median | 16 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.547 | 0.542 | 0.552 | mean | 841 |
| <a id="attempts-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.83 | 1.81 | 1.85 | mean | 460 |
| <a id="attempts-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.83 | 1.81 | 1.85 | mean | 460 |
| <a id="bodies-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.35 | 3.31 | 3.4 | mean | 460 |
| <a id="bytes-attempt-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 18.6 kB | 18.6 kB | 18.6 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 39.5 kB | 39 kB | 40.1 kB | mean | 460 |
| <a id="bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 33.9 kB | 33.5 kB | 34.4 kB | mean | 460 |
| <a id="bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 5.61 kB | 5.54 kB | 5.68 kB | mean | 460 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 1.02 MB | 1.01 MB | 1.04 MB | mean | 460 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 1.02 MB | 1.01 MB | 1.04 MB | mean | 460 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 1.82 kB | 1.81 kB | 1.84 kB | mean | 460 |
| <a id="cpu-coordinator-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 11.8 ms | 11.7 ms | 11.9 ms | median | 460 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 2.95 ms | 2.93 ms | 2.98 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 2.59 ms | 2.57 ms | 2.61 ms | median | 460 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 9.21 ms | 9.15 ms | 9.27 ms | median | 460 |
| <a id="cpu-party-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 43.4 ms | 43 ms | 43.7 ms | median | 460 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 37.2 ms | 37.1 ms | 37.2 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 38.7 ms | 38.4 ms | 39 ms | median | 460 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 36.7 ms | 36.7 ms | 36.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 30.8 ms | 30.6 ms | 31.1 ms | median | 460 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 11.3 ms | 11.3 ms | 11.4 ms | median | 460 |
| <a id="cpu-party-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 32.1 ms | 31.8 ms | 32.3 ms | median | 460 |
| <a id="cpu-party-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 11.4 ms | 11.3 ms | 11.5 ms | median | 460 |
| <a id="format-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.973 | 0.966 | 0.979 | mean | 473 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 78.9 kB | 77.9 kB | 79.9 kB | mean | 460 |
| <a id="in-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 78.7 kB | 77.7 kB | 79.7 kB | mean | 460 |
| <a id="in-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 202 B | 201 B | 204 B | mean | 460 |
| <a id="kits-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 460 |
| <a id="lists-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.03 | 1.02 | 1.04 | mean | 460 |
| <a id="rounds-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.15 | 2.12 | 2.17 | mean | 460 |
| <a id="rounds-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 2.1 | 2 | 6 | p90 | 460 |
| <a id="store-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 297 kB | 297 kB | 297 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 410 kB | 410 kB | 410 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.562 | 0.561 | 0.564 | mean | 841 |
| <a id="verify-bytes-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 99.8 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 56.9 ms | 56.5 ms | 57.3 ms | median | 460 |
| <a id="wall-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 41.2 ms | 41.2 ms | 41.2 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 36.2 ms | 35.9 ms | 36.5 ms | median | 460 |
| <a id="wall-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 20.7 ms | 20.6 ms | 20.9 ms | median | 460 |
| <a id="wall-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 30.6 ms | 18.6 ms | 55.5 ms | p90 | 460 |

<a id="t9-n13-f4-rounds3-width1-ahead1-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 1, ahead = 1, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds3-width1-ahead1-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>bytes-first | 79.4 kB | 74.6 kB | 149 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds3-width1-ahead1-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-levers-all-index-first"></a>wall-first | 193 ms | 191 ms | 197 ms | median | 16 |

<a id="t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 1, ahead = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, levers = all, index = first

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>accept | 0.552 | 0.502 | 0.602 | mean | 828 |
| <a id="attempts-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts | 1.81 | 1.66 | 1.99 | mean | 457 |
| <a id="attempts-used-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>attempts-used | 1.81 | 1.66 | 1.99 | mean | 457 |
| <a id="bodies-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bodies | 1.81 | 1.66 | 1.99 | mean | 457 |
| <a id="bytes-attempt-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-attempt | 10.5 kB | 10.5 kB | 10.5 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-later | 21.3 kB | 19.7 kB | 23.2 kB | mean | 457 |
| <a id="bytes-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-offline | 19.3 kB | 17.7 kB | 21 kB | mean | 457 |
| <a id="bytes-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>bytes-online | 2.03 kB | 1.94 kB | 2.13 kB | mean | 457 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-later | 1.03 MB | 945 kB | 1.12 MB | mean | 457 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-offline | 1.02 MB | 943 kB | 1.12 MB | mean | 457 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>coordinator-bytes-online | 1.98 kB | 1.93 kB | 2.04 kB | mean | 457 |
| <a id="cpu-coordinator-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator | 10.6 ms | 10.2 ms | 10.9 ms | median | 457 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-keygen | 3.07 ms | 3.05 ms | 3.1 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-offline | 3.36 ms | 3.22 ms | 3.5 ms | median | 457 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-coordinator-online | 7.19 ms | 6.99 ms | 7.4 ms | median | 457 |
| <a id="cpu-party-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party | 48 ms | 46.1 ms | 49.9 ms | median | 457 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-keygen | 38 ms | 37.9 ms | 38.1 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean | 42 ms | 40.3 ms | 43.7 ms | median | 457 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-keygen | 37 ms | 36.9 ms | 37 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-offline | 31.2 ms | 29.9 ms | 32.6 ms | median | 457 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-mean-online | 15.5 ms | 15 ms | 16 ms | median | 457 |
| <a id="cpu-party-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-offline | 32.5 ms | 31.1 ms | 33.9 ms | median | 457 |
| <a id="cpu-party-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>cpu-party-online | 15.5 ms | 15.1 ms | 16 ms | median | 457 |
| <a id="format-rate-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>format-rate | 0.96 | 0.946 | 0.973 | mean | 476 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-later | 79 kB | 72.8 kB | 86.3 kB | mean | 457 |
| <a id="in-bytes-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-offline | 78.7 kB | 72.6 kB | 86.1 kB | mean | 457 |
| <a id="in-bytes-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>in-bytes-online | 220 B | 214 B | 227 B | mean | 457 |
| <a id="kits-used-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>kits-used | 2.84 | 2.69 | 3.02 | mean | 457 |
| <a id="lists-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>lists | 1.05 | 1.03 | 1.07 | mean | 457 |
| <a id="rounds-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online | 4.95 | 4.75 | 5.18 | mean | 457 |
| <a id="rounds-online-p90-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>rounds-online-p90 | 7 | 4 | 14 | p90 | 457 |
| <a id="store-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store | 297 kB | 297 kB | 297 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>store-pool | 370 kB | 370 kB | 370 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>test-rate | 0.575 | 0.531 | 0.619 | mean | 828 |
| <a id="verify-bytes-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>verify-time | 99.9 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall | 60.9 ms | 58.5 ms | 63.2 ms | median | 457 |
| <a id="wall-keygen-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-keygen | 42.8 ms | 42.8 ms | 42.8 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-offline | 37.7 ms | 36 ms | 39.3 ms | median | 457 |
| <a id="wall-online-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online | 23.2 ms | 22.5 ms | 23.9 ms | median | 457 |
| <a id="wall-online-p90-t9-n13-f4-rounds3-width1-ahead1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-first"></a>wall-online-p90 | 37.9 ms | 16.5 ms | 79.9 ms | p90 | 457 |

<a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.551 | 0.531 | 0.57 | mean | 837 |
| <a id="attempts-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.82 | 1.75 | 1.88 | mean | 461 |
| <a id="attempts-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.82 | 1.75 | 1.88 | mean | 461 |
| <a id="bodies-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.37 | 3.36 | 3.38 | mean | 461 |
| <a id="bytes-attempt-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 10.5 kB | 10.5 kB | 10.5 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 23.3 kB | 22.6 kB | 24 kB | mean | 461 |
| <a id="bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 19.2 kB | 18.5 kB | 19.9 kB | mean | 461 |
| <a id="bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 4.07 kB | 4.06 kB | 4.07 kB | mean | 461 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 1.02 MB | 988 kB | 1.06 MB | mean | 461 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 1.02 MB | 986 kB | 1.06 MB | mean | 461 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 2.11 kB | 2.11 kB | 2.11 kB | mean | 461 |
| <a id="cpu-coordinator-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 19.1 ms | 19 ms | 19.2 ms | median | 461 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 2.93 ms | 2.92 ms | 2.95 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 3.37 ms | 3.31 ms | 3.44 ms | median | 461 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.7 ms | 15.7 ms | 15.7 ms | median | 461 |
| <a id="cpu-party-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 54 ms | 53.5 ms | 54.5 ms | median | 461 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 39.4 ms | 38.7 ms | 40.1 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 46 ms | 45.5 ms | 46.5 ms | median | 461 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 37 ms | 37 ms | 37 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 30.6 ms | 30.1 ms | 31.1 ms | median | 461 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 22.2 ms | 22.2 ms | 22.2 ms | median | 461 |
| <a id="cpu-party-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 31.9 ms | 31.5 ms | 32.4 ms | median | 461 |
| <a id="cpu-party-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 22.3 ms | 22.3 ms | 22.3 ms | median | 461 |
| <a id="format-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.966 | 0.965 | 0.968 | mean | 477 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 78.8 kB | 76.1 kB | 81.8 kB | mean | 461 |
| <a id="in-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 78.6 kB | 75.8 kB | 81.5 kB | mean | 461 |
| <a id="in-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 235 B | 235 B | 235 B | mean | 461 |
| <a id="kits-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.46 | 6.45 | 6.46 | mean | 461 |
| <a id="lists-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.04 | 1.04 | 1.04 | mean | 461 |
| <a id="rounds-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.2 | 3.2 | 3.2 | mean | 461 |
| <a id="rounds-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 4 | 3 | 8 | p90 | 461 |
| <a id="store-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 297 kB | 297 kB | 297 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 396 kB | 396 kB | 396 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.57 | 0.55 | 0.59 | mean | 837 |
| <a id="verify-bytes-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 99.8 µs | 99.6 µs | 99.8 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 74.7 ms | 74.1 ms | 75.3 ms | median | 461 |
| <a id="wall-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 43.2 ms | 42.3 ms | 44.1 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 36.6 ms | 36 ms | 37.2 ms | median | 461 |
| <a id="wall-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 38.2 ms | 38.2 ms | 38.2 ms | median | 461 |
| <a id="wall-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 52.9 ms | 35.3 ms | 92.5 ms | p90 | 461 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 157 kB | 118 kB | 330 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 1.76 s | 1.76 s | 2.21 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, levers = all, index = last

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>bytes-first | 91.3 kB | 81.2 kB | 162 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-levers-all-index-last"></a>wall-first | 1.75 s | 1.75 s | 1.77 s | median | 8 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.44 | 0.44 | 0.44 | mean | 141 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 2.27 | 2.27 | 2.27 | mean | 62 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 2.27 | 2.27 | 2.27 | mean | 62 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 4.65 | 4.65 | 4.65 | mean | 62 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 15.2 kB | 15.2 kB | 15.2 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 42.6 kB | 42.6 kB | 42.6 kB | mean | 62 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 34.3 kB | 34.3 kB | 34.3 kB | mean | 62 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 8.35 kB | 8.35 kB | 8.35 kB | mean | 62 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 1.95 MB | 1.95 MB | 1.95 MB | mean | 62 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 1.95 MB | 1.95 MB | 1.95 MB | mean | 62 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 2.9 kB | 2.9 kB | 2.9 kB | mean | 62 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 18.4 ms | 18.4 ms | 18.4 ms | median | 62 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 11.9 ms | 11.9 ms | 11.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 4.95 ms | 4.95 ms | 4.95 ms | median | 62 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 13.4 ms | 13.4 ms | 13.4 ms | median | 62 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 743 ms | 743 ms | 743 ms | median | 62 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 818 ms | 818 ms | 818 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 722 ms | 722 ms | 722 ms | median | 62 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 804 ms | 804 ms | 804 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 700 ms | 700 ms | 700 ms | median | 62 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 31.7 ms | 31.7 ms | 31.7 ms | median | 62 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 711 ms | 711 ms | 711 ms | median | 62 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 31.9 ms | 31.9 ms | 31.9 ms | median | 62 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.925 | 0.925 | 0.925 | mean | 67 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 103 kB | 103 kB | 103 kB | mean | 62 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 103 kB | 103 kB | 103 kB | mean | 62 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 223 B | 223 B | 223 B | mean | 62 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 0 | 0 | 0 | mean | 62 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.08 | 1.08 | 1.08 | mean | 62 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 2.24 | 2.24 | 2.24 | mean | 62 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 2.9 | 2 | 6 | p90 | 62 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 1.03 MB | 1.03 MB | 1.03 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.475 | 0.475 | 0.475 | mean | 141 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 769 ms | 769 ms | 769 ms | median | 62 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 837 ms | 837 ms | 837 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 723 ms | 723 ms | 723 ms | median | 62 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 45.9 ms | 45.9 ms | 45.9 ms | median | 62 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 62.4 ms | 40.6 ms | 121 ms | p90 | 62 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, levers = all, index = last

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>accept | 0.543 | 0.543 | 0.543 | mean | 138 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts | 1.84 | 1.84 | 1.84 | mean | 75 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>attempts-used | 1.84 | 1.84 | 1.84 | mean | 75 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bodies | 3.28 | 3.28 | 3.28 | mean | 75 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-attempt | 8.36 kB | 8.36 kB | 8.36 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-later | 19.5 kB | 19.5 kB | 19.5 kB | mean | 75 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-offline | 15.6 kB | 15.6 kB | 15.6 kB | mean | 75 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>bytes-online | 3.92 kB | 3.92 kB | 3.92 kB | mean | 75 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-later | 1.53 MB | 1.53 MB | 1.53 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-offline | 1.53 MB | 1.53 MB | 1.53 MB | mean | 75 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>coordinator-bytes-online | 3.04 kB | 3.04 kB | 3.04 kB | mean | 75 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator | 20.4 ms | 20.4 ms | 20.4 ms | median | 75 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-keygen | 14.6 ms | 14.6 ms | 14.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-offline | 4.82 ms | 4.82 ms | 4.82 ms | median | 75 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-coordinator-online | 15.6 ms | 15.6 ms | 15.6 ms | median | 75 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party | 528 ms | 528 ms | 528 ms | median | 75 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-keygen | 838 ms | 838 ms | 838 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean | 494 ms | 494 ms | 494 ms | median | 75 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-keygen | 813 ms | 813 ms | 813 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-offline | 448 ms | 448 ms | 448 ms | median | 75 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-mean-online | 67.3 ms | 67.3 ms | 67.3 ms | median | 75 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-offline | 460 ms | 460 ms | 460 ms | median | 75 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>cpu-party-online | 68.2 ms | 68.2 ms | 68.2 ms | median | 75 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>format-rate | 0.962 | 0.962 | 0.962 | mean | 78 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-later | 80.8 kB | 80.8 kB | 80.8 kB | mean | 75 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-offline | 80.6 kB | 80.6 kB | 80.6 kB | mean | 75 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>in-bytes-online | 234 B | 234 B | 234 B | mean | 75 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>kits-used | 6.4 | 6.4 | 6.4 | mean | 75 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>lists | 1.04 | 1.04 | 1.04 | mean | 75 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-offline | 85 | 85 | 85 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online | 3.17 | 3.17 | 3.17 | mean | 75 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 75 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>store-pool | 376 kB | 376 kB | 376 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>test-rate | 0.565 | 0.565 | 0.565 | mean | 138 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall | 566 ms | 566 ms | 566 ms | median | 75 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-keygen | 860 ms | 860 ms | 860 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-offline | 479 ms | 479 ms | 479 ms | median | 75 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online | 87.1 ms | 87.1 ms | 87.1 ms | median | 75 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-levers-all-index-last"></a>wall-online-p90 | 102 ms | 78.7 ms | 157 ms | p90 | 75 |
