# Measured costs: Frazil

Rows count the steady state over whole batches, with one set of signers. At 17 of 21, 23 and 25 without a covering, a row holds one first signature. At 17 of 25 without a covering, a row holds eight batches of 36 attempts in three rounds, four in two rounds and one on Keccak; on the covering of degree 10 it holds four batches of 35. The bytes per signature vary by a seventh from batch to batch, while those per attempt do not. Rows are not scaled and a run holds few signatures: bytes, rounds and times per signature vary with the row accept. A holder that does not sign keeps a batch whole until all its items are spent, so the row store-pool can hold two batches. See the [page](../../ideas/test-hidden/frazil.md), [specification](../../specs/frazil.md), [frazil](../../code/frazil).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *degree*: the degree of points on a covering, where 5 of 9 and 17 of 25 have fixed signers; *rounds*: the least rounds after the message; *width*: positions that one step names; *ahead*: positions whose masks ride on a release; *length*: positions of a list; *slots*: gates that one message carries, with all holders as preparers; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams.

Costs of this design: *store-pool*: the most that a holder has in memory after a batch, with each vector packed.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh frazil 3-of-3 5-of-5 9-of-9` | measured, 8 | `163f9d9e8d62` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil 7-of-9 5-of-9 17-of-19` | measured, 8 | `163f9d9e8d62` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh frazil 13-of-19` | measured, 8 | `163f9d9e8d62` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh frazil streams=keccak 13-of-19 rounds=2` | measured, 8 | `163f9d9e8d62` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh frazil features=whitened streams=whitened 13-of-19` | measured, 8 | `ddf83561f1d4` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh frazil streams=keccak 13-of-19 rounds=3` | measured, 8 | `163f9d9e8d62` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh frazil 17-of-21` | measured, 8 | `163f9d9e8d62` |
| <a id="run-9"></a>9 | `taskset -c 0-24 bash code/bench.sh frazil 17-of-23` | measured, 25 | `163f9d9e8d62` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh frazil 17-of-25 degree=10` | measured, 8 | `163f9d9e8d62` |
| <a id="run-11"></a>11 | `taskset -c 0-24 bash code/bench.sh frazil 17-of-25 rounds=2 batches=4` | measured, 25 | `163f9d9e8d62` |
| <a id="run-12"></a>12 | `taskset -c 0-24 bash code/bench.sh frazil 17-of-25 rounds=3 batches=8` | measured, 25 | `163f9d9e8d62` |
| <a id="run-13"></a>13 | `taskset -c 0-24 bash code/bench.sh frazil streams=keccak 17-of-25 rounds=3 firsts=0` | measured, 25 | `163f9d9e8d62` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh frazil 21-of-25` | measured, 8 | `163f9d9e8d62` |

<a id="t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 297 kB | 264 kB | 528 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 165 ms | 163 ms | 187 ms | median | 16 |

<a id="t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 262 kB | 233 kB | 466 kB | mean | 16 |
| <a id="wall-first-t3-n3-f1-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 197 ms | 186 ms | 200 ms | median | 16 |

<a id="t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 3, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.541 | 0.537 | 0.545 | mean | 292 |
| <a id="attempts-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.85 | 1.84 | 1.86 | mean | 158 |
| <a id="attempts-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.85 | 1.84 | 1.86 | mean | 158 |
| <a id="bodies-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.4 | 3.38 | 3.42 | mean | 158 |
| <a id="bytes-attempt-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 68.2 kB | 68.2 kB | 68.2 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 93.7 kB | 93.7 kB | 93.7 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 132 kB | 132 kB | 132 kB | mean | 158 |
| <a id="bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 124 kB | 124 kB | 124 kB | mean | 158 |
| <a id="bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.55 kB | 7.51 kB | 7.59 kB | mean | 158 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 316 kB | 316 kB | 316 kB | mean | 158 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 315 kB | 315 kB | 315 kB | mean | 158 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 603 B | 599 B | 607 B | mean | 158 |
| <a id="cpu-coordinator-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 9.77 ms | 9.56 ms | 9.98 ms | median | 158 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.38 ms | 1.36 ms | 1.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 990 µs | 970 µs | 1.01 ms | median | 158 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 8.78 ms | 8.59 ms | 8.97 ms | median | 158 |
| <a id="cpu-party-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 63.5 ms | 63.5 ms | 63.5 ms | median | 158 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 16.5 ms | 16.4 ms | 16.5 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 62.7 ms | 62.6 ms | 62.7 ms | median | 158 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16.2 ms | 16.2 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 54.4 ms | 54.4 ms | 54.4 ms | median | 158 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.27 ms | 8.25 ms | 8.29 ms | median | 158 |
| <a id="cpu-party-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 55.2 ms | 55.2 ms | 55.2 ms | median | 158 |
| <a id="cpu-party-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.29 ms | 8.27 ms | 8.3 ms | median | 158 |
| <a id="format-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.981 | 0.975 | 0.988 | mean | 161 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 105 kB | 105 kB | 105 kB | mean | 158 |
| <a id="in-bytes-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 105 kB | 105 kB | mean | 158 |
| <a id="in-bytes-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 201 B | 200 B | 202 B | mean | 158 |
| <a id="kits-used-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 158 |
| <a id="lists-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.03 | mean | 158 |
| <a id="rounds-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.15 | 2.14 | 2.16 | mean | 158 |
| <a id="rounds-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 158 |
| <a id="store-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 28.8 kB | 28.8 kB | 28.8 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 282 kB | 282 kB | 282 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.551 | 0.544 | 0.559 | mean | 292 |
| <a id="verify-bytes-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 73.6 ms | 73.3 ms | 73.8 ms | median | 158 |
| <a id="wall-keygen-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 18 ms | 18 ms | 18.1 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 56.5 ms | 56.5 ms | 56.5 ms | median | 158 |
| <a id="wall-online-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 17.1 ms | 16.9 ms | 17.3 ms | median | 158 |
| <a id="wall-online-p90-t3-n3-f1-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 29.4 ms | 14.8 ms | 44.2 ms | p90 | 158 |

<a id="t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 3, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.529 | 0.503 | 0.556 | mean | 291 |
| <a id="attempts-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.89 | 1.8 | 1.99 | mean | 154 |
| <a id="attempts-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.89 | 1.8 | 1.99 | mean | 154 |
| <a id="bodies-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.39 | 3.26 | 3.53 | mean | 154 |
| <a id="bytes-attempt-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 59.3 kB | 59.3 kB | 59.4 kB | mean | 288 |
| <a id="bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 93.7 kB | 93.7 kB | 93.7 kB | mean | 2 |
| <a id="bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 118 kB | 113 kB | 123 kB | mean | 154 |
| <a id="bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 111 kB | 107 kB | 115 kB | mean | 154 |
| <a id="bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.85 kB | 6.6 kB | 7.12 kB | mean | 154 |
| <a id="coordinator-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 303 kB | 303 kB | 303 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 323 kB | 311 kB | 336 kB | mean | 154 |
| <a id="coordinator-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 322 kB | 310 kB | 335 kB | mean | 154 |
| <a id="coordinator-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 694 B | 685 B | 703 B | mean | 154 |
| <a id="cpu-coordinator-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 16.9 ms | 16.8 ms | 17 ms | median | 154 |
| <a id="cpu-coordinator-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.43 ms | 1.4 ms | 1.46 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.12 ms | 1.1 ms | 1.15 ms | median | 154 |
| <a id="cpu-coordinator-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.8 ms | 15.7 ms | 15.9 ms | median | 154 |
| <a id="cpu-party-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 73.6 ms | 72.5 ms | 74.6 ms | median | 154 |
| <a id="cpu-party-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 16.3 ms | 16.3 ms | 16.3 ms | median | 2 |
| <a id="cpu-party-mean-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 72.6 ms | 71.4 ms | 73.9 ms | median | 154 |
| <a id="cpu-party-mean-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 15.9 ms | 15.9 ms | 16 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 57.1 ms | 56 ms | 58.3 ms | median | 154 |
| <a id="cpu-party-mean-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.5 ms | 15.4 ms | 15.6 ms | median | 154 |
| <a id="cpu-party-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 58 ms | 57 ms | 58.9 ms | median | 154 |
| <a id="cpu-party-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.6 ms | 15.5 ms | 15.7 ms | median | 154 |
| <a id="format-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.981 | 0.974 | 0.988 | mean | 157 |
| <a id="in-bytes-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 108 kB | 104 kB | 112 kB | mean | 154 |
| <a id="in-bytes-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 107 kB | 103 kB | 112 kB | mean | 154 |
| <a id="in-bytes-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 231 B | 228 B | 234 B | mean | 154 |
| <a id="kits-used-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.43 | 6.3 | 6.57 | mean | 154 |
| <a id="lists-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.03 | mean | 154 |
| <a id="rounds-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.17 | 3.11 | 3.23 | mean | 154 |
| <a id="rounds-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 154 |
| <a id="store-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 28.8 kB | 28.8 kB | 28.8 kB | mean | 2 |
| <a id="store-pool-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 283 kB | 283 kB | 283 kB | mean | 1 |
| <a id="test-rate-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.54 | 0.517 | 0.562 | mean | 291 |
| <a id="verify-bytes-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 91.5 ms | 90.5 ms | 92.5 ms | median | 154 |
| <a id="wall-keygen-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 17.9 ms | 17.8 ms | 17.9 ms | median | 2 |
| <a id="wall-offline-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 60 ms | 59.2 ms | 60.9 ms | median | 154 |
| <a id="wall-online-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.5 ms | 31.3 ms | 31.6 ms | median | 154 |
| <a id="wall-online-p90-t3-n3-f1-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 43.1 ms | 28.9 ms | 72.2 ms | p90 | 154 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 170 kB | 161 kB | 311 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds2-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 42.3 ms | 41.6 ms | 44.6 ms | median | 16 |

<a id="t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 141 kB | 133 kB | 265 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-rounds3-width3-ahead0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 56.8 ms | 53.5 ms | 59.4 ms | median | 16 |

<a id="t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.536 | 0.53 | 0.541 | mean | 859 |
| <a id="attempts-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.87 | 1.85 | 1.89 | mean | 460 |
| <a id="attempts-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.87 | 1.85 | 1.89 | mean | 460 |
| <a id="bodies-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.37 | 3.36 | 3.37 | mean | 460 |
| <a id="bytes-attempt-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 37.5 kB | 37.5 kB | 37.5 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 77.8 kB | 76.9 kB | 78.8 kB | mean | 460 |
| <a id="bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 70.4 kB | 69.5 kB | 71.3 kB | mean | 460 |
| <a id="bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.48 kB | 7.47 kB | 7.49 kB | mean | 460 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 423 kB | 417 kB | 428 kB | mean | 460 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 422 kB | 417 kB | 428 kB | mean | 460 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 599 B | 596 B | 601 B | mean | 460 |
| <a id="cpu-coordinator-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 9.57 ms | 9.56 ms | 9.58 ms | median | 460 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.36 ms | 1.35 ms | 1.36 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.2 ms | 1.2 ms | 1.2 ms | median | 460 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 8.37 ms | 8.36 ms | 8.38 ms | median | 460 |
| <a id="cpu-party-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 16.7 ms | 16.5 ms | 16.8 ms | median | 460 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 9.67 ms | 9.67 ms | 9.67 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 14.5 ms | 14.4 ms | 14.6 ms | median | 460 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 9.33 ms | 9.31 ms | 9.34 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 8.34 ms | 8.25 ms | 8.42 ms | median | 460 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.2 ms | 8.19 ms | 8.2 ms | median | 460 |
| <a id="cpu-party-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.48 ms | 8.37 ms | 8.59 ms | median | 460 |
| <a id="cpu-party-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.22 ms | 8.21 ms | 8.22 ms | median | 460 |
| <a id="format-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.989 | 0.983 | 0.996 | mean | 465 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 104 kB | 107 kB | mean | 460 |
| <a id="in-bytes-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 106 kB | 104 kB | 107 kB | mean | 460 |
| <a id="in-bytes-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 200 B | 199 B | 200 B | mean | 460 |
| <a id="kits-used-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 460 |
| <a id="lists-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1.01 | 1.02 | mean | 460 |
| <a id="rounds-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.13 | 2.13 | 2.14 | mean | 460 |
| <a id="rounds-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 460 |
| <a id="store-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 61.4 kB | 61.4 kB | 61.4 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store-pool | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.541 | 0.533 | 0.55 | mean | 859 |
| <a id="verify-bytes-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.5 µs | 99.4 µs | 99.7 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 26.6 ms | 26.4 ms | 26.7 ms | median | 460 |
| <a id="wall-keygen-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 11.1 ms | 11.1 ms | 11.1 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 9.96 ms | 9.85 ms | 10.1 ms | median | 460 |
| <a id="wall-online-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 16.6 ms | 16.6 ms | 16.6 ms | median | 460 |
| <a id="wall-online-p90-t3-n4-f1-rounds2-width3-ahead0-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 29.2 ms | 14.8 ms | 59.1 ms | p90 | 460 |

<a id="t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.583 | 0.576 | 0.59 | mean | 857 |
| <a id="attempts-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.71 | 1.69 | 1.73 | mean | 500 |
| <a id="attempts-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.71 | 1.69 | 1.73 | mean | 500 |
| <a id="bodies-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.33 | 3.31 | 3.36 | mean | 500 |
| <a id="bytes-attempt-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 30.1 kB | 30.1 kB | 30.1 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 58.8 kB | 57.7 kB | 59.9 kB | mean | 500 |
| <a id="bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 52.1 kB | 51 kB | 53.1 kB | mean | 500 |
| <a id="bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.73 kB | 6.69 kB | 6.78 kB | mean | 500 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 388 kB | 380 kB | 396 kB | mean | 500 |
| <a id="coordinator-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 387 kB | 380 kB | 395 kB | mean | 500 |
| <a id="coordinator-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 696 B | 696 B | 697 B | mean | 500 |
| <a id="cpu-coordinator-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 16.5 ms | 16.5 ms | 16.5 ms | median | 500 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.4 ms | 1.37 ms | 1.43 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.25 ms | 1.23 ms | 1.26 ms | median | 500 |
| <a id="cpu-coordinator-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.3 ms | 15.2 ms | 15.3 ms | median | 500 |
| <a id="cpu-party-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 23.1 ms | 23 ms | 23.2 ms | median | 500 |
| <a id="cpu-party-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 9.77 ms | 9.68 ms | 9.86 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 19.1 ms | 19 ms | 19.2 ms | median | 500 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 9.38 ms | 9.33 ms | 9.42 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 7.6 ms | 7.49 ms | 7.71 ms | median | 500 |
| <a id="cpu-party-mean-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.3 ms | 15.3 ms | 15.3 ms | median | 500 |
| <a id="cpu-party-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 7.81 ms | 7.7 ms | 7.92 ms | median | 500 |
| <a id="cpu-party-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.3 ms | 15.3 ms | 15.3 ms | median | 500 |
| <a id="format-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.975 | 0.973 | 0.976 | mean | 513 |
| <a id="in-bytes-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 97 kB | 95.1 kB | 99 kB | mean | 500 |
| <a id="in-bytes-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 96.8 kB | 94.9 kB | 98.7 kB | mean | 500 |
| <a id="in-bytes-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 232 B | 232 B | 232 B | mean | 500 |
| <a id="kits-used-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.4 | 6.39 | 6.4 | mean | 500 |
| <a id="lists-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.03 | mean | 500 |
| <a id="rounds-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.16 | 3.16 | 3.17 | mean | 500 |
| <a id="rounds-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 500 |
| <a id="store-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 61.4 kB | 61.4 kB | 61.4 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store-pool | 465 kB | 465 kB | 465 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.599 | 0.591 | 0.606 | mean | 857 |
| <a id="verify-bytes-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 40 ms | 39.8 ms | 40.1 ms | median | 500 |
| <a id="wall-keygen-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 11.4 ms | 11.2 ms | 11.5 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 9.36 ms | 9.23 ms | 9.49 ms | median | 500 |
| <a id="wall-online-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 30.6 ms | 30.6 ms | 30.6 ms | median | 500 |
| <a id="wall-online-p90-t3-n4-f1-rounds3-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 42.8 ms | 28.6 ms | 71.6 ms | p90 | 500 |

<a id="t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 5, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 334 kB | 267 kB | 801 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 185 ms | 185 ms | 186 ms | median | 16 |

<a id="t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 5, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 233 kB | 233 kB | 233 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 213 ms | 212 ms | 214 ms | median | 16 |

<a id="t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 5, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.536 | 0.528 | 0.545 | mean | 289 |
| <a id="attempts-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.86 | 1.84 | 1.89 | mean | 155 |
| <a id="attempts-used-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.86 | 1.84 | 1.89 | mean | 155 |
| <a id="bodies-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.41 | 3.38 | 3.43 | mean | 155 |
| <a id="bytes-attempt-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 68.6 kB | 68.6 kB | 68.6 kB | mean | 288 |
| <a id="bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 95.8 kB | 95.8 kB | 95.8 kB | mean | 2 |
| <a id="bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 134 kB | 131 kB | 136 kB | mean | 155 |
| <a id="bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 127 kB | 125 kB | 130 kB | mean | 155 |
| <a id="bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.11 kB | 6.06 kB | 6.15 kB | mean | 155 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 523 kB | 523 kB | 523 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 537 kB | 526 kB | 547 kB | mean | 155 |
| <a id="coordinator-bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 536 kB | 525 kB | 546 kB | mean | 155 |
| <a id="coordinator-bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 995 B | 988 B | 1 kB | mean | 155 |
| <a id="cpu-coordinator-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 9.89 ms | 9.84 ms | 9.95 ms | median | 155 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.67 ms | 1.67 ms | 1.67 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.22 ms | 1.2 ms | 1.24 ms | median | 155 |
| <a id="cpu-coordinator-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 8.67 ms | 8.63 ms | 8.71 ms | median | 155 |
| <a id="cpu-party-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 74.6 ms | 73.4 ms | 75.7 ms | median | 155 |
| <a id="cpu-party-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 17.7 ms | 17.7 ms | 17.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 73.7 ms | 72.7 ms | 74.7 ms | median | 155 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17.4 ms | 17.4 ms | 17.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 65.3 ms | 64.4 ms | 66.2 ms | median | 155 |
| <a id="cpu-party-mean-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.41 ms | 8.35 ms | 8.48 ms | median | 155 |
| <a id="cpu-party-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 66.1 ms | 65.1 ms | 67.2 ms | median | 155 |
| <a id="cpu-party-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.47 ms | 8.39 ms | 8.56 ms | median | 155 |
| <a id="format-rate-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.994 | 0.988 | 1 | mean | 156 |
| <a id="in-bytes-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 107 kB | 105 kB | 109 kB | mean | 155 |
| <a id="in-bytes-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 107 kB | 105 kB | 109 kB | mean | 155 |
| <a id="in-bytes-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 199 B | 198 B | 200 B | mean | 155 |
| <a id="kits-used-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 155 |
| <a id="lists-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1 | 1.01 | mean | 155 |
| <a id="rounds-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.14 | 2.14 | 2.14 | mean | 155 |
| <a id="rounds-online-p90-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 155 |
| <a id="store-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 48.2 kB | 48.2 kB | 48.2 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 287 kB | 287 kB | 287 kB | mean | 1 |
| <a id="test-rate-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.54 | 0.528 | 0.552 | mean | 289 |
| <a id="verify-bytes-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 86.5 ms | 84.8 ms | 88.2 ms | median | 155 |
| <a id="wall-keygen-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 19.7 ms | 19.7 ms | 19.7 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 69.2 ms | 67.6 ms | 70.7 ms | median | 155 |
| <a id="wall-online-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 17.3 ms | 17.1 ms | 17.6 ms | median | 155 |
| <a id="wall-online-p90-t5-n5-f2-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 29.9 ms | 15.1 ms | 47.4 ms | p90 | 155 |

<a id="t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 5, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.573 | 0.552 | 0.593 | mean | 288 |
| <a id="attempts-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.75 | 1.69 | 1.81 | mean | 165 |
| <a id="attempts-used-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.75 | 1.69 | 1.81 | mean | 165 |
| <a id="bodies-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.31 | 3.28 | 3.34 | mean | 165 |
| <a id="bytes-attempt-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 59.4 kB | 59.3 kB | 59.4 kB | mean | 288 |
| <a id="bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 95.8 kB | 95.8 kB | 95.8 kB | mean | 2 |
| <a id="bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 109 kB | 104 kB | 113 kB | mean | 165 |
| <a id="bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 104 kB | 99.4 kB | 108 kB | mean | 165 |
| <a id="bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.99 kB | 4.94 kB | 5.03 kB | mean | 165 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 523 kB | 523 kB | 523 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 503 kB | 483 kB | 525 kB | mean | 165 |
| <a id="coordinator-bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 502 kB | 481 kB | 524 kB | mean | 165 |
| <a id="coordinator-bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.16 kB | 1.16 kB | 1.17 kB | mean | 165 |
| <a id="cpu-coordinator-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 16.6 ms | 16.5 ms | 16.6 ms | median | 165 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.71 ms | 1.7 ms | 1.72 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.2 ms | 1.18 ms | 1.23 ms | median | 165 |
| <a id="cpu-coordinator-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.3 ms | 15.4 ms | median | 165 |
| <a id="cpu-party-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 77.8 ms | 76.6 ms | 79 ms | median | 165 |
| <a id="cpu-party-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 18 ms | 17.9 ms | 18.1 ms | median | 2 |
| <a id="cpu-party-mean-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 77.2 ms | 75.8 ms | 78.5 ms | median | 165 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17.6 ms | 17.6 ms | 17.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 61.8 ms | 60.4 ms | 63.2 ms | median | 165 |
| <a id="cpu-party-mean-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 165 |
| <a id="cpu-party-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 62.4 ms | 61.2 ms | 63.7 ms | median | 165 |
| <a id="cpu-party-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 165 |
| <a id="format-rate-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.971 | 0.966 | 0.975 | mean | 170 |
| <a id="in-bytes-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 101 kB | 96.5 kB | 105 kB | mean | 165 |
| <a id="in-bytes-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 100 kB | 96.3 kB | 105 kB | mean | 165 |
| <a id="in-bytes-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 233 B | 232 B | 233 B | mean | 165 |
| <a id="kits-used-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.38 | 6.38 | 6.38 | mean | 165 |
| <a id="lists-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 165 |
| <a id="rounds-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.16 | 3.16 | 3.16 | mean | 165 |
| <a id="rounds-online-p90-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 165 |
| <a id="store-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 48.2 kB | 48.2 kB | 48.2 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 278 kB | 278 kB | 278 kB | mean | 1 |
| <a id="test-rate-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.59 | 0.566 | 0.614 | mean | 288 |
| <a id="verify-bytes-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 95.5 ms | 94.1 ms | 96.8 ms | median | 165 |
| <a id="wall-keygen-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 20.2 ms | 20 ms | 20.3 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 64.5 ms | 63.2 ms | 65.9 ms | median | 165 |
| <a id="wall-online-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 30.9 ms | 30.9 ms | 31 ms | median | 165 |
| <a id="wall-online-p90-t5-n5-f2-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 31.7 ms | 29 ms | 58 ms | p90 | 165 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 119 kB | 104 kB | 202 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 51.4 ms | 50.5 ms | 57.5 ms | median | 16 |

<a id="t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 75.7 kB | 75.7 kB | 75.7 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 76.4 ms | 73.7 ms | 78.2 ms | median | 16 |

<a id="t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.521 | 0.503 | 0.538 | mean | 858 |
| <a id="attempts-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.92 | 1.86 | 1.99 | mean | 447 |
| <a id="attempts-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.92 | 1.86 | 1.99 | mean | 447 |
| <a id="bodies-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.38 | 3.36 | 3.39 | mean | 447 |
| <a id="bytes-attempt-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 27.9 kB | 27.9 kB | 27.9 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 59.9 kB | 58.2 kB | 61.7 kB | mean | 447 |
| <a id="bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 53.9 kB | 52.1 kB | 55.7 kB | mean | 447 |
| <a id="bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.06 kB | 6.03 kB | 6.08 kB | mean | 447 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 761 kB | 736 kB | 788 kB | mean | 447 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 760 kB | 735 kB | 787 kB | mean | 447 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1 kB | 1 kB | 1.01 kB | mean | 447 |
| <a id="cpu-coordinator-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.2 ms | 10.2 ms | 10.2 ms | median | 447 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.73 ms | 1.71 ms | 1.74 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.56 ms | 1.55 ms | 1.57 ms | median | 447 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 8.61 ms | 8.6 ms | 8.62 ms | median | 447 |
| <a id="cpu-party-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 18 ms | 17.9 ms | 18.2 ms | median | 447 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 12 ms | 12 ms | 12 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 15.4 ms | 15.2 ms | 15.6 ms | median | 447 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.7 ms | 11.6 ms | 11.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.5 ms | 9.33 ms | 9.67 ms | median | 447 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.27 ms | 8.25 ms | 8.28 ms | median | 447 |
| <a id="cpu-party-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 9.73 ms | 9.57 ms | 9.9 ms | median | 447 |
| <a id="cpu-party-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.3 ms | 8.29 ms | 8.31 ms | median | 447 |
| <a id="format-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.98 | 0.977 | 0.983 | mean | 456 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 109 kB | 105 kB | 113 kB | mean | 447 |
| <a id="in-bytes-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 109 kB | 105 kB | 112 kB | mean | 447 |
| <a id="in-bytes-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 201 B | 200 B | 201 B | mean | 447 |
| <a id="kits-used-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 447 |
| <a id="lists-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 447 |
| <a id="rounds-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.15 | 2.14 | 2.15 | mean | 447 |
| <a id="rounds-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 447 |
| <a id="store-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 89.7 kB | 89.7 kB | 89.7 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 430 kB | 430 kB | 430 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.531 | 0.515 | 0.548 | mean | 858 |
| <a id="verify-bytes-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.5 µs | 99.4 µs | 99.6 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 28.7 ms | 28.6 ms | 28.9 ms | median | 447 |
| <a id="wall-keygen-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 14 ms | 13.9 ms | 14 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.8 ms | 11.6 ms | 12 ms | median | 447 |
| <a id="wall-online-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 16.9 ms | 16.9 ms | 17 ms | median | 447 |
| <a id="wall-online-p90-t5-n7-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 29.9 ms | 15.1 ms | 46.2 ms | p90 | 447 |

<a id="t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.565 | 0.552 | 0.577 | mean | 859 |
| <a id="attempts-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.73 | 1.81 | mean | 485 |
| <a id="attempts-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.73 | 1.81 | mean | 485 |
| <a id="bodies-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.33 | 3.26 | 3.41 | mean | 485 |
| <a id="bytes-attempt-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 21 kB | 21 kB | 21 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 42.4 kB | 41.7 kB | 43 kB | mean | 485 |
| <a id="bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 37.4 kB | 36.8 kB | 37.9 kB | mean | 485 |
| <a id="bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.02 kB | 4.91 kB | 5.14 kB | mean | 485 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 700 kB | 690 kB | 710 kB | mean | 485 |
| <a id="coordinator-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 698 kB | 688 kB | 709 kB | mean | 485 |
| <a id="coordinator-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.16 kB | 1.15 kB | 1.17 kB | mean | 485 |
| <a id="cpu-coordinator-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 17.1 ms | 17 ms | 17.2 ms | median | 485 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.76 ms | 1.75 ms | 1.78 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.73 ms | 1.72 ms | 1.75 ms | median | 485 |
| <a id="cpu-coordinator-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.2 ms | 15.5 ms | median | 485 |
| <a id="cpu-party-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 24.7 ms | 24.6 ms | 24.9 ms | median | 485 |
| <a id="cpu-party-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 12 ms | 12 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 20.1 ms | 19.9 ms | 20.2 ms | median | 485 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.6 ms | 11.6 ms | 11.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.08 ms | 9.02 ms | 9.13 ms | median | 485 |
| <a id="cpu-party-mean-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.4 ms | 15.3 ms | 15.5 ms | median | 485 |
| <a id="cpu-party-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 9.33 ms | 9.29 ms | 9.37 ms | median | 485 |
| <a id="cpu-party-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.4 ms | 15.3 ms | 15.6 ms | median | 485 |
| <a id="format-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.978 | 0.972 | 0.984 | mean | 496 |
| <a id="in-bytes-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 100 kB | 98.6 kB | 101 kB | mean | 485 |
| <a id="in-bytes-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 99.8 kB | 98.3 kB | 101 kB | mean | 485 |
| <a id="in-bytes-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 231 B | 229 B | 234 B | mean | 485 |
| <a id="kits-used-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.39 | 6.29 | 6.49 | mean | 485 |
| <a id="lists-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.03 | mean | 485 |
| <a id="rounds-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.16 | 3.12 | 3.2 | mean | 485 |
| <a id="rounds-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3.6 | 3 | 7 | p90 | 485 |
| <a id="store-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 89.7 kB | 89.7 kB | 89.7 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 420 kB | 420 kB | 420 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.577 | 0.568 | 0.587 | mean | 859 |
| <a id="verify-bytes-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.8 µs | 99.6 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 42.3 ms | 42 ms | 42.6 ms | median | 485 |
| <a id="wall-keygen-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 14.1 ms | 14 ms | 14.2 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.5 ms | 11.4 ms | 11.5 ms | median | 485 |
| <a id="wall-online-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 30.9 ms | 30.6 ms | 31.1 ms | median | 485 |
| <a id="wall-online-p90-t5-n7-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 41 ms | 28.9 ms | 72.7 ms | p90 | 485 |

<a id="t5-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>

## t = 5, n = 9, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>bytes-first | 161 kB | 152 kB | 304 kB | mean | 16 |
| <a id="wall-first-t5-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>wall-first | 323 ms | 321 ms | 325 ms | median | 16 |

<a id="t5-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>

## t = 5, n = 9, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>bytes-first | 131 kB | 116 kB | 231 kB | mean | 16 |
| <a id="wall-first-t5-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>wall-first | 423 ms | 421 ms | 437 ms | median | 16 |

<a id="t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>

## t = 5, n = 9, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>accept | 0.491 | 0.421 | 0.562 | mean | 289 |
| <a id="attempts-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts | 2.04 | 1.78 | 2.38 | mean | 142 |
| <a id="attempts-used-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts-used | 2.04 | 1.78 | 2.38 | mean | 142 |
| <a id="bodies-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bodies | 3.57 | 3.41 | 3.79 | mean | 142 |
| <a id="bytes-attempt-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-attempt | 32.8 kB | 32.8 kB | 32.8 kB | mean | 288 |
| <a id="bytes-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-keygen | 88 kB | 88 kB | 88 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-later | 72.9 kB | 64.4 kB | 84.2 kB | mean | 142 |
| <a id="bytes-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-offline | 66.5 kB | 58.3 kB | 77.4 kB | mean | 142 |
| <a id="bytes-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-online | 6.39 kB | 6.11 kB | 6.76 kB | mean | 142 |
| <a id="coordinator-bytes-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-keygen | 1.06 MB | 1.06 MB | 1.06 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-later | 901 kB | 790 kB | 1.05 MB | mean | 142 |
| <a id="coordinator-bytes-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-offline | 900 kB | 789 kB | 1.05 MB | mean | 142 |
| <a id="coordinator-bytes-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-online | 1 kB | 995 B | 1.01 kB | mean | 142 |
| <a id="cpu-coordinator-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator | 11.4 ms | 11 ms | 11.8 ms | median | 142 |
| <a id="cpu-coordinator-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-keygen | 2.46 ms | 2.46 ms | 2.46 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-offline | 2.21 ms | 2.05 ms | 2.37 ms | median | 142 |
| <a id="cpu-coordinator-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-online | 9.18 ms | 8.93 ms | 9.43 ms | median | 142 |
| <a id="cpu-party-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party | 89.7 ms | 83.8 ms | 95.7 ms | median | 142 |
| <a id="cpu-party-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-keygen | 28.3 ms | 25.6 ms | 31 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean | 76.6 ms | 71.5 ms | 81.8 ms | median | 142 |
| <a id="cpu-party-mean-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-keygen | 22.3 ms | 22 ms | 22.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-offline | 71.7 ms | 66.7 ms | 76.8 ms | median | 142 |
| <a id="cpu-party-mean-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-online | 8.8 ms | 8.58 ms | 9.02 ms | median | 142 |
| <a id="cpu-party-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-offline | 80.9 ms | 75.2 ms | 86.7 ms | median | 142 |
| <a id="cpu-party-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-online | 8.82 ms | 8.6 ms | 9.05 ms | median | 142 |
| <a id="format-rate-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>format-rate | 0.986 | 0.976 | 1 | mean | 144 |
| <a id="in-bytes-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-keygen | 117 kB | 117 kB | 117 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-later | 104 kB | 90.8 kB | 121 kB | mean | 142 |
| <a id="in-bytes-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-offline | 103 kB | 90.6 kB | 120 kB | mean | 142 |
| <a id="in-bytes-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-online | 201 B | 199 B | 202 B | mean | 142 |
| <a id="kits-used-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>kits-used | 0 | 0 | 0 | mean | 142 |
| <a id="lists-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>lists | 1.01 | 1 | 1.02 | mean | 142 |
| <a id="rounds-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-keygen | 35 | 35 | 35 | mean | 2 |
| <a id="rounds-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online | 2.2 | 2.16 | 2.26 | mean | 142 |
| <a id="rounds-online-p90-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 142 |
| <a id="store-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store | 115 kB | 115 kB | 115 kB | mean | 2 |
| <a id="store-pool-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store-pool | 265 kB | 265 kB | 265 kB | mean | 1 |
| <a id="test-rate-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>test-rate | 0.498 | 0.421 | 0.576 | mean | 289 |
| <a id="verify-bytes-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall | 111 ms | 105 ms | 117 ms | median | 142 |
| <a id="wall-keygen-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-keygen | 31.6 ms | 28.5 ms | 34.6 ms | median | 2 |
| <a id="wall-offline-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-offline | 93.1 ms | 87.7 ms | 98.5 ms | median | 142 |
| <a id="wall-online-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online | 18 ms | 17.5 ms | 18.5 ms | median | 142 |
| <a id="wall-online-p90-t5-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online-p90 | 30 ms | 15.1 ms | 45.5 ms | p90 | 142 |

<a id="t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>

## t = 5, n = 9, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>accept | 0.533 | 0.507 | 0.559 | mean | 289 |
| <a id="attempts-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts | 1.88 | 1.79 | 1.97 | mean | 154 |
| <a id="attempts-used-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts-used | 1.88 | 1.79 | 1.97 | mean | 154 |
| <a id="bodies-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bodies | 3.39 | 3.26 | 3.53 | mean | 154 |
| <a id="bytes-attempt-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-attempt | 23.9 kB | 23.8 kB | 24.1 kB | mean | 288 |
| <a id="bytes-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-keygen | 89.1 kB | 89.1 kB | 89.1 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-later | 47.2 kB | 45.2 kB | 49.5 kB | mean | 154 |
| <a id="bytes-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-offline | 44.7 kB | 42.3 kB | 47.5 kB | mean | 154 |
| <a id="bytes-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-online | 5.1 kB | 4.91 kB | 5.31 kB | mean | 154 |
| <a id="coordinator-bytes-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-keygen | 1.06 MB | 1.06 MB | 1.06 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-later | 826 kB | 786 kB | 871 kB | mean | 154 |
| <a id="coordinator-bytes-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-offline | 825 kB | 784 kB | 870 kB | mean | 154 |
| <a id="coordinator-bytes-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-online | 1.16 kB | 1.13 kB | 1.18 kB | mean | 154 |
| <a id="cpu-coordinator-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator | 17.7 ms | 17.4 ms | 18 ms | median | 154 |
| <a id="cpu-coordinator-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-keygen | 2.48 ms | 2.46 ms | 2.5 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-offline | 2.27 ms | 2.21 ms | 2.33 ms | median | 154 |
| <a id="cpu-coordinator-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-online | 15.4 ms | 15.2 ms | 15.7 ms | median | 154 |
| <a id="cpu-party-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party | 87.5 ms | 87.2 ms | 87.8 ms | median | 154 |
| <a id="cpu-party-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-keygen | 22.3 ms | 22.1 ms | 22.6 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean | 77.3 ms | 75.4 ms | 79.2 ms | median | 154 |
| <a id="cpu-party-mean-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-keygen | 21.1 ms | 20.9 ms | 21.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-offline | 68.6 ms | 66.8 ms | 70.4 ms | median | 154 |
| <a id="cpu-party-mean-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-online | 15.7 ms | 15.5 ms | 15.9 ms | median | 154 |
| <a id="cpu-party-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-offline | 80 ms | 75.9 ms | 84.1 ms | median | 154 |
| <a id="cpu-party-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-online | 16.5 ms | 16.3 ms | 16.7 ms | median | 154 |
| <a id="format-rate-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>format-rate | 0.981 | 0.961 | 1 | mean | 157 |
| <a id="in-bytes-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-later | 94.9 kB | 90.3 kB | 100 kB | mean | 154 |
| <a id="in-bytes-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-offline | 94.7 kB | 90 kB | 99.8 kB | mean | 154 |
| <a id="in-bytes-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-online | 231 B | 226 B | 237 B | mean | 154 |
| <a id="kits-used-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>kits-used | 6.43 | 6.26 | 6.62 | mean | 154 |
| <a id="lists-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>lists | 1.02 | 1 | 1.04 | mean | 154 |
| <a id="rounds-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-keygen | 35 | 35 | 35 | mean | 2 |
| <a id="rounds-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online | 3.17 | 3.09 | 3.26 | mean | 154 |
| <a id="rounds-online-p90-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online-p90 | 3 | 3 | 11 | p90 | 154 |
| <a id="store-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store | 116 kB | 116 kB | 116 kB | mean | 2 |
| <a id="store-pool-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store-pool | 261 kB | 261 kB | 261 kB | mean | 1 |
| <a id="test-rate-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>test-rate | 0.543 | 0.528 | 0.559 | mean | 289 |
| <a id="verify-bytes-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall | 121 ms | 118 ms | 124 ms | median | 154 |
| <a id="wall-keygen-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-keygen | 25.3 ms | 25.1 ms | 25.5 ms | median | 2 |
| <a id="wall-offline-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-offline | 89.1 ms | 86.6 ms | 91.6 ms | median | 154 |
| <a id="wall-online-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online | 32.1 ms | 31.7 ms | 32.5 ms | median | 154 |
| <a id="wall-online-p90-t5-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online-p90 | 43.3 ms | 28.8 ms | 115 ms | p90 | 154 |

<a id="t7-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>

## t = 7, n = 9, f = 2, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>bytes-first | 195 kB | 153 kB | 424 kB | mean | 16 |
| <a id="wall-first-t7-n9-f2-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>wall-first | 330 ms | 321 ms | 412 ms | median | 16 |

<a id="t7-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>

## t = 7, n = 9, f = 2, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>bytes-first | 114 kB | 112 kB | 114 kB | mean | 16 |
| <a id="wall-first-t7-n9-f2-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run-degree3"></a>wall-first | 444 ms | 421 ms | 463 ms | median | 16 |

<a id="t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>

## t = 7, n = 9, f = 2, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>accept | 0.578 | 0.569 | 0.586 | mean | 289 |
| <a id="attempts-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts | 1.73 | 1.71 | 1.76 | mean | 167 |
| <a id="attempts-used-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts-used | 1.73 | 1.71 | 1.76 | mean | 167 |
| <a id="bodies-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bodies | 3.29 | 3.25 | 3.33 | mean | 167 |
| <a id="bytes-attempt-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-attempt | 30.5 kB | 30.5 kB | 30.5 kB | mean | 288 |
| <a id="bytes-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-keygen | 84.7 kB | 84.7 kB | 84.7 kB | mean | 2 |
| <a id="bytes-later-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-later | 58.1 kB | 57.1 kB | 59.2 kB | mean | 167 |
| <a id="bytes-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-offline | 52.6 kB | 51.7 kB | 53.6 kB | mean | 167 |
| <a id="bytes-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-online | 5.5 kB | 5.43 kB | 5.56 kB | mean | 167 |
| <a id="coordinator-bytes-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-keygen | 1.01 MB | 1.01 MB | 1.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-later | 785 kB | 772 kB | 800 kB | mean | 167 |
| <a id="coordinator-bytes-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-offline | 784 kB | 770 kB | 798 kB | mean | 167 |
| <a id="coordinator-bytes-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-online | 1.38 kB | 1.38 kB | 1.38 kB | mean | 167 |
| <a id="cpu-coordinator-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator | 10.3 ms | 10.2 ms | 10.3 ms | median | 167 |
| <a id="cpu-coordinator-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-keygen | 2.24 ms | 2.22 ms | 2.27 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-offline | 1.69 ms | 1.68 ms | 1.7 ms | median | 167 |
| <a id="cpu-coordinator-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-online | 8.58 ms | 8.53 ms | 8.64 ms | median | 167 |
| <a id="cpu-party-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party | 75.7 ms | 75.4 ms | 76 ms | median | 167 |
| <a id="cpu-party-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-keygen | 20.6 ms | 20.6 ms | 20.6 ms | median | 2 |
| <a id="cpu-party-mean-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean | 66.4 ms | 65.8 ms | 66.9 ms | median | 167 |
| <a id="cpu-party-mean-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-keygen | 19.6 ms | 19.6 ms | 19.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-offline | 60.1 ms | 59.5 ms | 60.6 ms | median | 167 |
| <a id="cpu-party-mean-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-online | 8.11 ms | 8.06 ms | 8.16 ms | median | 167 |
| <a id="cpu-party-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-offline | 69.8 ms | 68.9 ms | 70.7 ms | median | 167 |
| <a id="cpu-party-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-online | 8.13 ms | 8.08 ms | 8.19 ms | median | 167 |
| <a id="format-rate-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>format-rate | 1 | 1 | 1 | mean | 167 |
| <a id="in-bytes-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-keygen | 112 kB | 112 kB | 112 kB | mean | 2 |
| <a id="in-bytes-later-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-later | 88.1 kB | 86.5 kB | 89.7 kB | mean | 167 |
| <a id="in-bytes-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-offline | 87.9 kB | 86.3 kB | 89.5 kB | mean | 167 |
| <a id="in-bytes-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-online | 197 B | 197 B | 197 B | mean | 167 |
| <a id="kits-used-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>kits-used | 0 | 0 | 0 | mean | 167 |
| <a id="lists-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>lists | 1 | 1 | 1 | mean | 167 |
| <a id="rounds-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online | 2.1 | 2.08 | 2.11 | mean | 167 |
| <a id="rounds-online-p90-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 167 |
| <a id="store-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store | 114 kB | 114 kB | 114 kB | mean | 2 |
| <a id="store-pool-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store-pool | 421 kB | 421 kB | 421 kB | mean | 1 |
| <a id="test-rate-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>test-rate | 0.578 | 0.569 | 0.586 | mean | 289 |
| <a id="verify-bytes-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall | 95.1 ms | 94.3 ms | 95.8 ms | median | 167 |
| <a id="wall-keygen-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-keygen | 23.2 ms | 23.2 ms | 23.3 ms | median | 2 |
| <a id="wall-offline-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-offline | 78.3 ms | 77.7 ms | 79 ms | median | 167 |
| <a id="wall-online-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online | 16.7 ms | 16.6 ms | 16.8 ms | median | 167 |
| <a id="wall-online-p90-t7-n9-f2-rounds2-width3-ahead0-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online-p90 | 15.9 ms | 15.2 ms | 46.5 ms | p90 | 167 |

<a id="t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>

## t = 7, n = 9, f = 2, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, degree = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>accept | 0.552 | 0.538 | 0.566 | mean | 288 |
| <a id="attempts-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts | 1.81 | 1.77 | 1.86 | mean | 159 |
| <a id="attempts-used-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>attempts-used | 1.81 | 1.77 | 1.86 | mean | 159 |
| <a id="bodies-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bodies | 3.4 | 3.35 | 3.44 | mean | 159 |
| <a id="bytes-attempt-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-attempt | 22.3 kB | 22.2 kB | 22.3 kB | mean | 288 |
| <a id="bytes-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-keygen | 84.7 kB | 84.7 kB | 84.7 kB | mean | 2 |
| <a id="bytes-later-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-later | 44.7 kB | 44 kB | 45.4 kB | mean | 159 |
| <a id="bytes-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-offline | 40.3 kB | 39.6 kB | 41.1 kB | mean | 159 |
| <a id="bytes-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>bytes-online | 4.39 kB | 4.32 kB | 4.46 kB | mean | 159 |
| <a id="coordinator-bytes-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-keygen | 1.01 MB | 1.01 MB | 1.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-later | 820 kB | 805 kB | 836 kB | mean | 159 |
| <a id="coordinator-bytes-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-offline | 819 kB | 804 kB | 834 kB | mean | 159 |
| <a id="coordinator-bytes-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>coordinator-bytes-online | 1.64 kB | 1.61 kB | 1.68 kB | mean | 159 |
| <a id="cpu-coordinator-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator | 18.9 ms | 18.3 ms | 19.4 ms | median | 159 |
| <a id="cpu-coordinator-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-keygen | 2.34 ms | 2.33 ms | 2.35 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-offline | 3.35 ms | 2.67 ms | 4.04 ms | median | 159 |
| <a id="cpu-coordinator-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-coordinator-online | 15.5 ms | 15.3 ms | 15.7 ms | median | 159 |
| <a id="cpu-party-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party | 88.3 ms | 87.7 ms | 89 ms | median | 159 |
| <a id="cpu-party-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-keygen | 27.6 ms | 24.7 ms | 30.4 ms | median | 2 |
| <a id="cpu-party-mean-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean | 78.1 ms | 77.7 ms | 78.5 ms | median | 159 |
| <a id="cpu-party-mean-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-keygen | 20.9 ms | 20.6 ms | 21.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-offline | 65.9 ms | 65.3 ms | 66.5 ms | median | 159 |
| <a id="cpu-party-mean-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-mean-online | 15.7 ms | 15.5 ms | 15.9 ms | median | 159 |
| <a id="cpu-party-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-offline | 72.7 ms | 71.9 ms | 73.6 ms | median | 159 |
| <a id="cpu-party-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>cpu-party-online | 16 ms | 15.8 ms | 16.3 ms | median | 159 |
| <a id="format-rate-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>format-rate | 0.964 | 0.942 | 0.987 | mean | 165 |
| <a id="in-bytes-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-keygen | 112 kB | 112 kB | 112 kB | mean | 2 |
| <a id="in-bytes-later-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-later | 92 kB | 90.3 kB | 93.7 kB | mean | 159 |
| <a id="in-bytes-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-offline | 91.7 kB | 90.1 kB | 93.5 kB | mean | 159 |
| <a id="in-bytes-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>in-bytes-online | 235 B | 230 B | 240 B | mean | 159 |
| <a id="kits-used-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>kits-used | 6.45 | 6.31 | 6.59 | mean | 159 |
| <a id="lists-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>lists | 1.04 | 1.01 | 1.06 | mean | 159 |
| <a id="rounds-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online | 3.21 | 3.14 | 3.27 | mean | 159 |
| <a id="rounds-online-p90-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>rounds-online-p90 | 3.2 | 3 | 8 | p90 | 159 |
| <a id="store-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store | 114 kB | 114 kB | 114 kB | mean | 2 |
| <a id="store-pool-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>store-pool | 398 kB | 398 kB | 398 kB | mean | 1 |
| <a id="test-rate-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>test-rate | 0.573 | 0.545 | 0.601 | mean | 288 |
| <a id="verify-bytes-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall | 118 ms | 116 ms | 119 ms | median | 159 |
| <a id="wall-keygen-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-keygen | 30.3 ms | 27.3 ms | 33.2 ms | median | 2 |
| <a id="wall-offline-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-offline | 85.5 ms | 83.8 ms | 87.2 ms | median | 159 |
| <a id="wall-online-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online | 32 ms | 31.5 ms | 32.5 ms | median | 159 |
| <a id="wall-online-p90-t7-n9-f2-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run-degree3"></a>wall-online-p90 | 43.5 ms | 28.9 ms | 91.5 ms | p90 | 159 |

<a id="t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 9, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 279 kB | 279 kB | 279 kB | mean | 16 |
| <a id="wall-first-t9-n9-f4-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 202 ms | 200 ms | 204 ms | median | 16 |

<a id="t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 9, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 251 kB | 236 kB | 473 kB | mean | 16 |
| <a id="wall-first-t9-n9-f4-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 226 ms | 225 ms | 232 ms | median | 16 |

<a id="t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 9, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.517 | 0.517 | 0.517 | mean | 288 |
| <a id="attempts-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.93 | 1.93 | 1.93 | mean | 149 |
| <a id="attempts-used-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.93 | 1.93 | 1.93 | mean | 149 |
| <a id="bodies-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.38 | 3.28 | 3.48 | mean | 149 |
| <a id="bytes-attempt-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 71 kB | 71 kB | 71 kB | mean | 288 |
| <a id="bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 103 kB | 103 kB | 103 kB | mean | 2 |
| <a id="bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 143 kB | 142 kB | 144 kB | mean | 149 |
| <a id="bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 137 kB | 136 kB | 138 kB | mean | 149 |
| <a id="bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.65 kB | 5.5 kB | 5.8 kB | mean | 149 |
| <a id="coordinator-bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1 MB | 998 kB | 1.01 MB | mean | 149 |
| <a id="coordinator-bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1 MB | 996 kB | 1.01 MB | mean | 149 |
| <a id="coordinator-bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.81 kB | 1.81 kB | 1.81 kB | mean | 149 |
| <a id="cpu-coordinator-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.3 ms | 11.2 ms | 11.4 ms | median | 149 |
| <a id="cpu-coordinator-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.49 ms | 2.48 ms | 2.5 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.88 ms | 1.87 ms | 1.89 ms | median | 149 |
| <a id="cpu-coordinator-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.44 ms | 9.32 ms | 9.56 ms | median | 149 |
| <a id="cpu-party-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 81.3 ms | 81.3 ms | 81.4 ms | median | 149 |
| <a id="cpu-party-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 22.4 ms | 22.3 ms | 22.5 ms | median | 2 |
| <a id="cpu-party-mean-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 80.5 ms | 80.5 ms | 80.5 ms | median | 149 |
| <a id="cpu-party-mean-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 21.7 ms | 21.5 ms | 21.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 72 ms | 71.8 ms | 72.1 ms | median | 149 |
| <a id="cpu-party-mean-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.54 ms | 8.41 ms | 8.67 ms | median | 149 |
| <a id="cpu-party-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 72.8 ms | 72.7 ms | 72.9 ms | median | 149 |
| <a id="cpu-party-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.6 ms | 8.46 ms | 8.74 ms | median | 149 |
| <a id="format-rate-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.987 | 0.987 | 0.987 | mean | 151 |
| <a id="in-bytes-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 112 kB | 111 kB | 112 kB | mean | 149 |
| <a id="in-bytes-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 111 kB | 111 kB | 112 kB | mean | 149 |
| <a id="in-bytes-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 201 B | 201 B | 201 B | mean | 149 |
| <a id="kits-used-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 149 |
| <a id="lists-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.03 | mean | 149 |
| <a id="rounds-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.15 | 2.12 | 2.17 | mean | 149 |
| <a id="rounds-online-p90-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 149 |
| <a id="store-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 57.7 kB | 57.7 kB | 57.7 kB | mean | 2 |
| <a id="store-pool-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 299 kB | 299 kB | 299 kB | mean | 1 |
| <a id="test-rate-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.524 | 0.524 | 0.524 | mean | 288 |
| <a id="verify-bytes-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 94.9 ms | 94.6 ms | 95.2 ms | median | 149 |
| <a id="wall-keygen-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 25.6 ms | 25.6 ms | 25.6 ms | median | 2 |
| <a id="wall-offline-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 76.7 ms | 76.7 ms | 76.7 ms | median | 149 |
| <a id="wall-online-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 18.2 ms | 17.9 ms | 18.5 ms | median | 149 |
| <a id="wall-online-p90-t9-n9-f4-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 31.4 ms | 16.1 ms | 64.5 ms | p90 | 149 |

<a id="t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 9, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.563 | 0.524 | 0.604 | mean | 284 |
| <a id="attempts-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.65 | 1.91 | mean | 160 |
| <a id="attempts-used-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.65 | 1.91 | mean | 160 |
| <a id="bodies-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.28 | 3.21 | 3.36 | mean | 160 |
| <a id="bytes-attempt-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 59.7 kB | 59.6 kB | 59.7 kB | mean | 288 |
| <a id="bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 103 kB | 103 kB | 103 kB | mean | 2 |
| <a id="bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 111 kB | 106 kB | 117 kB | mean | 160 |
| <a id="bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 107 kB | 102 kB | 113 kB | mean | 160 |
| <a id="bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 3.96 kB | 3.89 kB | 4.04 kB | mean | 160 |
| <a id="coordinator-bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 933 kB | 889 kB | 982 kB | mean | 160 |
| <a id="coordinator-bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 931 kB | 887 kB | 980 kB | mean | 160 |
| <a id="coordinator-bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.06 kB | 2.05 kB | 2.07 kB | mean | 160 |
| <a id="cpu-coordinator-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 17.4 ms | 17.3 ms | 17.5 ms | median | 160 |
| <a id="cpu-coordinator-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.5 ms | 2.49 ms | 2.5 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.07 ms | 1.97 ms | 2.16 ms | median | 160 |
| <a id="cpu-coordinator-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.3 ms | 15.3 ms | 15.4 ms | median | 160 |
| <a id="cpu-party-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 87.4 ms | 87.2 ms | 87.6 ms | median | 160 |
| <a id="cpu-party-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 24.1 ms | 23.4 ms | 24.8 ms | median | 2 |
| <a id="cpu-party-mean-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 84.4 ms | 83.3 ms | 85.4 ms | median | 160 |
| <a id="cpu-party-mean-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 22.8 ms | 22.4 ms | 23.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 68.9 ms | 67.8 ms | 70 ms | median | 160 |
| <a id="cpu-party-mean-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 160 |
| <a id="cpu-party-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 72 ms | 71.8 ms | 72.2 ms | median | 160 |
| <a id="cpu-party-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 160 |
| <a id="format-rate-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.988 | 0.987 | 0.988 | mean | 162 |
| <a id="in-bytes-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 104 kB | 98.8 kB | 109 kB | mean | 160 |
| <a id="in-bytes-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 103 kB | 98.5 kB | 109 kB | mean | 160 |
| <a id="in-bytes-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 229 B | 228 B | 230 B | mean | 160 |
| <a id="kits-used-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.26 | 6.25 | 6.28 | mean | 160 |
| <a id="lists-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1.01 | 1.01 | mean | 160 |
| <a id="rounds-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.12 | 3.1 | 3.14 | mean | 160 |
| <a id="rounds-online-p90-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 160 |
| <a id="store-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 57.7 kB | 57.7 kB | 57.7 kB | mean | 2 |
| <a id="store-pool-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 238 kB | 238 kB | 238 kB | mean | 1 |
| <a id="test-rate-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.57 | 0.531 | 0.612 | mean | 284 |
| <a id="verify-bytes-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 109 ms | 108 ms | 109 ms | median | 160 |
| <a id="wall-keygen-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 27.2 ms | 26.3 ms | 28.2 ms | median | 2 |
| <a id="wall-offline-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 77.3 ms | 76.9 ms | 77.7 ms | median | 160 |
| <a id="wall-online-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.4 ms | 31.4 ms | 31.4 ms | median | 160 |
| <a id="wall-online-p90-t9-n9-f4-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 33.1 ms | 29.6 ms | 79.6 ms | p90 | 160 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 120 kB | 109 kB | 213 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds2-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 70.8 ms | 62.8 ms | 71.8 ms | median | 16 |

<a id="t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 92.5 kB | 77.9 kB | 156 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-rounds3-width3-ahead0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 95.2 ms | 90.8 ms | 99.8 ms | median | 16 |

<a id="t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.534 | 0.51 | 0.558 | mean | 863 |
| <a id="attempts-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.87 | 1.79 | 1.96 | mean | 461 |
| <a id="attempts-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.87 | 1.79 | 1.96 | mean | 461 |
| <a id="bodies-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.37 | 3.36 | 3.38 | mean | 461 |
| <a id="bytes-attempt-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 24.7 kB | 24.7 kB | 24.7 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 52 kB | 50 kB | 54.2 kB | mean | 461 |
| <a id="bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 46.4 kB | 44.3 kB | 48.6 kB | mean | 461 |
| <a id="bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.63 kB | 5.61 kB | 5.65 kB | mean | 461 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.05 MB | 1.01 MB | 1.11 MB | mean | 461 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.05 MB | 1.01 MB | 1.1 MB | mean | 461 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.39 kB | 1.39 kB | 1.39 kB | mean | 461 |
| <a id="cpu-coordinator-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.8 ms | 10.7 ms | 10.8 ms | median | 461 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.22 ms | 2.21 ms | 2.24 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.87 ms | 1.84 ms | 1.91 ms | median | 461 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 8.92 ms | 8.9 ms | 8.93 ms | median | 461 |
| <a id="cpu-party-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 21.2 ms | 20.8 ms | 21.5 ms | median | 461 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 16.7 ms | 16.7 ms | 16.7 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 18.2 ms | 17.9 ms | 18.5 ms | median | 461 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16.2 ms | 16.2 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 12.3 ms | 12.1 ms | 12.6 ms | median | 461 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.38 ms | 8.37 ms | 8.39 ms | median | 461 |
| <a id="cpu-party-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.9 ms | 12.6 ms | 13.2 ms | median | 461 |
| <a id="cpu-party-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.4 ms | 8.39 ms | 8.4 ms | median | 461 |
| <a id="format-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.996 | 0.995 | 0.996 | mean | 463 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 101 kB | 111 kB | mean | 461 |
| <a id="in-bytes-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 101 kB | 110 kB | mean | 461 |
| <a id="in-bytes-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 198 B | 198 B | 198 B | mean | 461 |
| <a id="kits-used-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 461 |
| <a id="lists-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 461 |
| <a id="rounds-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.13 | 2.12 | 2.13 | mean | 461 |
| <a id="rounds-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 461 |
| <a id="store-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 120 kB | 120 kB | 120 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.536 | 0.513 | 0.56 | mean | 863 |
| <a id="verify-bytes-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 32.8 ms | 32.4 ms | 33.1 ms | median | 461 |
| <a id="wall-keygen-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 19.5 ms | 19.5 ms | 19.5 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 15.4 ms | 15.1 ms | 15.7 ms | median | 461 |
| <a id="wall-online-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 17.3 ms | 17.3 ms | 17.4 ms | median | 461 |
| <a id="wall-online-p90-t7-n10-f3-rounds2-width3-ahead0-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 30.4 ms | 15.4 ms | 47 ms | p90 | 461 |

<a id="t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.569 | 0.552 | 0.586 | mean | 865 |
| <a id="attempts-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.76 | 1.71 | 1.81 | mean | 492 |
| <a id="attempts-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.76 | 1.71 | 1.81 | mean | 492 |
| <a id="bodies-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.34 | 3.31 | 3.36 | mean | 492 |
| <a id="bytes-attempt-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 16.8 kB | 16.8 kB | 16.8 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 33.9 kB | 33 kB | 34.8 kB | mean | 492 |
| <a id="bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 29.6 kB | 28.7 kB | 30.4 kB | mean | 492 |
| <a id="bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.32 kB | 4.29 kB | 4.35 kB | mean | 492 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 986 kB | 959 kB | 1.01 MB | mean | 492 |
| <a id="coordinator-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 984 kB | 957 kB | 1.01 MB | mean | 492 |
| <a id="coordinator-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.64 kB | 1.63 kB | 1.64 kB | mean | 492 |
| <a id="cpu-coordinator-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 17.6 ms | 17.6 ms | 17.7 ms | median | 492 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.22 ms | 2.21 ms | 2.23 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.17 ms | 2.12 ms | 2.22 ms | median | 492 |
| <a id="cpu-coordinator-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 492 |
| <a id="cpu-party-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 27.6 ms | 27.5 ms | 27.8 ms | median | 492 |
| <a id="cpu-party-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 16.9 ms | 16.8 ms | 17 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 22.7 ms | 22.5 ms | 22.8 ms | median | 492 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16.2 ms | 16.2 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 11.8 ms | 11.6 ms | 11.9 ms | median | 492 |
| <a id="cpu-party-mean-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.6 ms | 15.6 ms | 15.6 ms | median | 492 |
| <a id="cpu-party-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.1 ms | 11.9 ms | 12.2 ms | median | 492 |
| <a id="cpu-party-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.6 ms | 15.6 ms | 15.6 ms | median | 492 |
| <a id="format-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.967 | 0.962 | 0.972 | mean | 509 |
| <a id="in-bytes-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 98.6 kB | 95.9 kB | 101 kB | mean | 492 |
| <a id="in-bytes-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 98.4 kB | 95.7 kB | 101 kB | mean | 492 |
| <a id="in-bytes-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 234 B | 233 B | 235 B | mean | 492 |
| <a id="kits-used-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.4 | 6.4 | 6.4 | mean | 492 |
| <a id="lists-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.04 | mean | 492 |
| <a id="rounds-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.18 | 3.18 | 3.18 | mean | 492 |
| <a id="rounds-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 492 |
| <a id="store-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 120 kB | 120 kB | 120 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store-pool | 401 kB | 401 kB | 401 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.588 | 0.568 | 0.609 | mean | 865 |
| <a id="verify-bytes-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 46.3 ms | 46 ms | 46.6 ms | median | 492 |
| <a id="wall-keygen-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 19.6 ms | 19.6 ms | 19.7 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 15.1 ms | 14.9 ms | 15.4 ms | median | 492 |
| <a id="wall-online-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.2 ms | 31.2 ms | 31.2 ms | median | 492 |
| <a id="wall-online-p90-t7-n10-f3-rounds3-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 33.1 ms | 29.1 ms | 89.4 ms | p90 | 492 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 133 kB | 115 kB | 225 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 135 ms | 134 ms | 137 ms | median | 16 |

<a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 84.8 kB | 80 kB | 158 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 195 ms | 193 ms | 205 ms | median | 16 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.493 | 0.475 | 0.511 | mean | 842 |
| <a id="attempts-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.03 | 1.96 | 2.1 | mean | 415 |
| <a id="attempts-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.03 | 1.96 | 2.1 | mean | 415 |
| <a id="bodies-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.52 | 3.4 | 3.65 | mean | 415 |
| <a id="bytes-attempt-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 22.5 kB | 22.5 kB | 22.5 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 51.4 kB | 49.6 kB | 53.3 kB | mean | 415 |
| <a id="bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 45.5 kB | 43.9 kB | 47.2 kB | mean | 415 |
| <a id="bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.87 kB | 5.69 kB | 6.07 kB | mean | 415 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.48 MB | 1.43 MB | 1.54 MB | mean | 415 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.48 MB | 1.43 MB | 1.53 MB | mean | 415 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.82 kB | 1.8 kB | 1.84 kB | mean | 415 |
| <a id="cpu-coordinator-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 12.6 ms | 12.4 ms | 12.8 ms | median | 415 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.04 ms | 3 ms | 3.07 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.91 ms | 2.85 ms | 2.97 ms | median | 415 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.67 ms | 9.51 ms | 9.83 ms | median | 415 |
| <a id="cpu-party-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 51.4 ms | 50.5 ms | 52.2 ms | median | 415 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 39.2 ms | 38.3 ms | 40.2 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 46.4 ms | 45.6 ms | 47.2 ms | median | 415 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 36.6 ms | 36.5 ms | 36.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 38.3 ms | 37.6 ms | 39 ms | median | 415 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 11.7 ms | 11.6 ms | 11.9 ms | median | 415 |
| <a id="cpu-party-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 39.7 ms | 39 ms | 40.4 ms | median | 415 |
| <a id="cpu-party-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 11.8 ms | 11.6 ms | 11.9 ms | median | 415 |
| <a id="format-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.966 | 0.986 | mean | 425 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 114 kB | 110 kB | 118 kB | mean | 415 |
| <a id="in-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 114 kB | 110 kB | 118 kB | mean | 415 |
| <a id="in-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 202 B | 200 B | 205 B | mean | 415 |
| <a id="kits-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 415 |
| <a id="lists-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.03 | mean | 415 |
| <a id="rounds-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.2 | 2.15 | 2.25 | mean | 415 |
| <a id="rounds-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 415 |
| <a id="store-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 283 kB | 283 kB | 283 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 410 kB | 410 kB | 410 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.505 | 0.492 | 0.518 | mean | 842 |
| <a id="verify-bytes-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.4 µs | 100 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 65.7 ms | 64.6 ms | 66.8 ms | median | 415 |
| <a id="wall-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 43.4 ms | 42.2 ms | 44.6 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 44.1 ms | 43.3 ms | 45 ms | median | 415 |
| <a id="wall-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 21.6 ms | 21.3 ms | 21.9 ms | median | 415 |
| <a id="wall-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 34.5 ms | 18.7 ms | 70.7 ms | p90 | 415 |

<a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.602 | 0.6 | 0.603 | mean | 839 |
| <a id="attempts-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.66 | 1.66 | 1.67 | mean | 505 |
| <a id="attempts-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.66 | 1.66 | 1.67 | mean | 505 |
| <a id="bodies-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.27 | 3.24 | 3.31 | mean | 505 |
| <a id="bytes-attempt-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 14.2 kB | 14.2 kB | 14.2 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 27.6 kB | 27.4 kB | 27.8 kB | mean | 505 |
| <a id="bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 23.7 kB | 23.5 kB | 23.8 kB | mean | 505 |
| <a id="bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 3.96 kB | 3.91 kB | 4 kB | mean | 505 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.21 MB | 1.21 MB | 1.22 MB | mean | 505 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.21 MB | 1.21 MB | 1.22 MB | mean | 505 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.09 kB | 2.07 kB | 2.12 kB | mean | 505 |
| <a id="cpu-coordinator-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.4 ms | 18.3 ms | 18.5 ms | median | 505 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.91 ms | 2.89 ms | 2.93 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.99 ms | 2.96 ms | 3.02 ms | median | 505 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.3 ms | 15.5 ms | median | 505 |
| <a id="cpu-party-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 54.2 ms | 54 ms | 54.4 ms | median | 505 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 37.2 ms | 37.1 ms | 37.2 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 46.3 ms | 46.1 ms | 46.5 ms | median | 505 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 36.5 ms | 36.4 ms | 36.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 31.1 ms | 31.1 ms | 31.2 ms | median | 505 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 21.8 ms | 21.7 ms | 22 ms | median | 505 |
| <a id="cpu-party-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 32.3 ms | 32.3 ms | 32.4 ms | median | 505 |
| <a id="cpu-party-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 21.9 ms | 21.8 ms | 22.1 ms | median | 505 |
| <a id="format-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.969 | 0.958 | 0.981 | mean | 521 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93.5 kB | 92.9 kB | 94.1 kB | mean | 505 |
| <a id="in-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 93.3 kB | 92.7 kB | 93.8 kB | mean | 505 |
| <a id="in-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 232 B | 230 B | 235 B | mean | 505 |
| <a id="kits-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.36 | 6.28 | 6.44 | mean | 505 |
| <a id="lists-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.04 | mean | 505 |
| <a id="rounds-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.12 | 3.19 | mean | 505 |
| <a id="rounds-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 10 | p90 | 505 |
| <a id="store-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 283 kB | 283 kB | 283 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 393 kB | 393 kB | 393 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.621 | 0.615 | 0.627 | mean | 839 |
| <a id="verify-bytes-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.5 µs | 99.9 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 74.3 ms | 74.1 ms | 74.5 ms | median | 505 |
| <a id="wall-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 41 ms | 41 ms | 41.1 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 36.7 ms | 36.7 ms | 36.7 ms | median | 505 |
| <a id="wall-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 37.6 ms | 37.3 ms | 37.8 ms | median | 505 |
| <a id="wall-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 38 ms | 35.2 ms | 127 ms | p90 | 505 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 201 kB | 121 kB | 336 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 2.84 s | 1.91 s | 4.25 s | median | 8 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = keccak, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>bytes-first | 133 kB | 116 kB | 229 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>wall-first | 12.2 s | 12.2 s | 12.3 s | median | 8 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = whitened, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>bytes-first | 162 kB | 121 kB | 444 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>wall-first | 2.41 s | 2.4 s | 2.41 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 84.6 kB | 84.6 kB | 84.6 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 1.79 s | 1.79 s | 1.81 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = keccak, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>bytes-first | 95.1 kB | 84.6 kB | 169 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-keccak-keygen-run"></a>wall-first | 11.5 s | 11.3 s | 11.7 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = whitened, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>bytes-first | 95.3 kB | 84.6 kB | 171 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-whitened-keygen-run"></a>wall-first | 2.05 s | 2.04 s | 2.06 s | median | 8 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.564 | 0.564 | 0.564 | mean | 140 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.77 | 1.77 | mean | 79 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.77 | 1.77 | mean | 79 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.3 | 4.3 | 4.3 | mean | 79 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 18.2 kB | 18.2 kB | 18.2 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 39.9 kB | 39.9 kB | 39.9 kB | mean | 79 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 32.2 kB | 32.2 kB | 32.2 kB | mean | 79 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.75 kB | 7.75 kB | 7.75 kB | mean | 79 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.97 MB | 1.97 MB | 1.97 MB | mean | 79 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.96 MB | 1.96 MB | 1.96 MB | mean | 79 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.75 kB | 2.75 kB | 2.75 kB | mean | 79 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 16.1 ms | 16.1 ms | 16.1 ms | median | 79 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 12.3 ms | 12.3 ms | 12.3 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.89 ms | 3.89 ms | 3.89 ms | median | 79 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 12.2 ms | 12.2 ms | 12.2 ms | median | 79 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 713 ms | 713 ms | 713 ms | median | 79 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 842 ms | 842 ms | 842 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 693 ms | 693 ms | 693 ms | median | 79 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 809 ms | 809 ms | 809 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 672 ms | 672 ms | 672 ms | median | 79 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 30.2 ms | 30.2 ms | 30.2 ms | median | 79 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 684 ms | 684 ms | 684 ms | median | 79 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 30.3 ms | 30.3 ms | 30.3 ms | median | 79 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.975 | 0.975 | 0.975 | mean | 81 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 104 kB | 104 kB | 104 kB | mean | 79 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 103 kB | 103 kB | 103 kB | mean | 79 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 211 B | 211 B | 211 B | mean | 79 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 79 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 79 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.1 | 2.1 | 2.1 | mean | 79 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 79 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.579 | 0.579 | 0.579 | mean | 140 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 736 ms | 736 ms | 736 ms | median | 79 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 867 ms | 867 ms | 867 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 693 ms | 693 ms | 693 ms | median | 79 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 43.4 ms | 43.4 ms | 43.4 ms | median | 79 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 43.5 ms | 41 ms | 80.9 ms | p90 | 79 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = keccak, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>accept | 0.531 | 0.531 | 0.531 | mean | 147 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts | 1.88 | 1.88 | 1.88 | mean | 78 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts-used | 1.88 | 1.88 | 1.88 | mean | 78 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bodies | 4.41 | 4.41 | 4.41 | mean | 78 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-attempt | 18.2 kB | 18.2 kB | 18.2 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-later | 40.5 kB | 40.5 kB | 40.5 kB | mean | 78 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-offline | 32.6 kB | 32.6 kB | 32.6 kB | mean | 78 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-online | 7.93 kB | 7.93 kB | 7.93 kB | mean | 78 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-later | 1.99 MB | 1.99 MB | 1.99 MB | mean | 78 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 1.99 MB | 1.99 MB | 1.99 MB | mean | 78 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-online | 2.75 kB | 2.75 kB | 2.75 kB | mean | 78 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator | 16.7 ms | 16.7 ms | 16.7 ms | median | 78 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 14.7 ms | 14.7 ms | 14.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 4.18 ms | 4.18 ms | 4.18 ms | median | 78 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-online | 12.5 ms | 12.5 ms | 12.5 ms | median | 78 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party | 5.35 s | 5.35 s | 5.35 s | median | 78 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-keygen | 4.01 s | 4.01 s | 4.01 s | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean | 5.11 s | 5.11 s | 5.11 s | median | 78 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 3.88 s | 3.88 s | 3.88 s | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 5.03 s | 5.03 s | 5.03 s | median | 78 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-online | 108 ms | 108 ms | 108 ms | median | 78 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-offline | 5.24 s | 5.24 s | 5.24 s | median | 78 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-online | 108 ms | 108 ms | 108 ms | median | 78 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>format-rate | 0.975 | 0.975 | 0.975 | mean | 80 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-later | 105 kB | 105 kB | 105 kB | mean | 78 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-offline | 105 kB | 105 kB | 105 kB | mean | 78 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-online | 212 B | 212 B | 212 B | mean | 78 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 78 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 78 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-online | 2.13 | 2.13 | 2.13 | mean | 78 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-online-p90 | 2 | 2 | 5 | p90 | 78 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>test-rate | 0.544 | 0.544 | 0.544 | mean | 147 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-time | 99.8 µs | 99.7 µs | 99.9 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall | 5.45 s | 5.45 s | 5.45 s | median | 78 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-keygen | 4.03 s | 4.03 s | 4.03 s | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-offline | 5.33 s | 5.33 s | 5.33 s | median | 78 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-online | 121 ms | 121 ms | 121 ms | median | 78 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-online-p90 | 123 ms | 116 ms | 255 ms | p90 | 78 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = whitened, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>accept | 0.429 | 0.429 | 0.429 | mean | 140 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>attempts | 2.33 | 2.33 | 2.33 | mean | 60 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>attempts-used | 2.33 | 2.33 | 2.33 | mean | 60 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bodies | 4.33 | 4.33 | 4.33 | mean | 60 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-attempt | 18.2 kB | 18.2 kB | 18.2 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-later | 50.2 kB | 50.2 kB | 50.2 kB | mean | 60 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-offline | 42.4 kB | 42.4 kB | 42.4 kB | mean | 60 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-online | 7.8 kB | 7.8 kB | 7.8 kB | mean | 60 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-later | 2.59 MB | 2.59 MB | 2.59 MB | mean | 60 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-offline | 2.59 MB | 2.59 MB | 2.59 MB | mean | 60 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-online | 2.76 kB | 2.76 kB | 2.76 kB | mean | 60 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator | 17.6 ms | 17.6 ms | 17.6 ms | median | 60 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-keygen | 11.6 ms | 11.6 ms | 11.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-offline | 4.91 ms | 4.91 ms | 4.91 ms | median | 60 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-online | 12.7 ms | 12.7 ms | 12.7 ms | median | 60 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party | 1.22 s | 1.22 s | 1.22 s | median | 60 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-keygen | 878 ms | 878 ms | 878 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean | 1.18 s | 1.18 s | 1.18 s | median | 60 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-keygen | 861 ms | 861 ms | 861 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-offline | 1.16 s | 1.16 s | 1.16 s | median | 60 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-online | 31.1 ms | 31.1 ms | 31.1 ms | median | 60 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-offline | 1.19 s | 1.19 s | 1.19 s | median | 60 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-online | 31.3 ms | 31.3 ms | 31.3 ms | median | 60 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>format-rate | 0.968 | 0.968 | 0.968 | mean | 62 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-later | 136 kB | 136 kB | 136 kB | mean | 60 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-offline | 136 kB | 136 kB | 136 kB | mean | 60 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-online | 212 B | 212 B | 212 B | mean | 60 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 60 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 60 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-online | 2.12 | 2.12 | 2.12 | mean | 60 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 60 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>test-rate | 0.443 | 0.443 | 0.443 | mean | 140 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>verify-time | 99.4 µs | 99.3 µs | 99.6 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall | 1.25 s | 1.25 s | 1.25 s | median | 60 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-keygen | 895 ms | 895 ms | 895 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-offline | 1.21 s | 1.21 s | 1.21 s | median | 60 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-online | 44.7 ms | 44.7 ms | 44.7 ms | median | 60 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-online-p90 | 44.9 ms | 41.9 ms | 85.3 ms | p90 | 60 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.569 | 0.569 | 0.569 | mean | 144 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.76 | 1.76 | 1.76 | mean | 82 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.76 | 1.76 | 1.76 | mean | 82 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.29 | 3.29 | 3.29 | mean | 82 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 11.3 kB | 11.3 kB | 11.3 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 23.3 kB | 23.3 kB | 23.3 kB | mean | 82 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 19.3 kB | 19.3 kB | 19.3 kB | mean | 82 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 3.91 kB | 3.91 kB | 3.91 kB | mean | 82 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.82 MB | 1.82 MB | 1.82 MB | mean | 82 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.82 MB | 1.82 MB | 1.82 MB | mean | 82 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.95 kB | 2.95 kB | 2.95 kB | mean | 82 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 19.9 ms | 19.9 ms | 19.9 ms | median | 82 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 14.5 ms | 14.5 ms | 14.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.38 ms | 4.38 ms | 4.38 ms | median | 82 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 82 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 575 ms | 575 ms | 575 ms | median | 82 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 838 ms | 838 ms | 838 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 540 ms | 540 ms | 540 ms | median | 82 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 822 ms | 822 ms | 822 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 495 ms | 495 ms | 495 ms | median | 82 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 66.6 ms | 66.6 ms | 66.6 ms | median | 82 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 509 ms | 509 ms | 509 ms | median | 82 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 67.1 ms | 67.1 ms | 67.1 ms | median | 82 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 82 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 96 kB | 96 kB | 96 kB | mean | 82 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.7 kB | 95.7 kB | 95.7 kB | mean | 82 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 227 B | 227 B | 227 B | mean | 82 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.29 | 6.29 | 6.29 | mean | 82 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 82 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.1 | 3.1 | 3.1 | mean | 82 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 4 | p90 | 82 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 988 kB | 988 kB | 988 kB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store-pool | 376 kB | 376 kB | 376 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.569 | 0.569 | 0.569 | mean | 144 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 601 ms | 601 ms | 601 ms | median | 82 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 859 ms | 859 ms | 859 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 517 ms | 517 ms | 517 ms | median | 82 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 84.1 ms | 84.1 ms | 84.1 ms | median | 82 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 94.6 ms | 78.8 ms | 135 ms | p90 | 82 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = keccak, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>accept | 0.574 | 0.574 | 0.574 | mean | 141 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts | 1.74 | 1.74 | 1.74 | mean | 81 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts-used | 1.74 | 1.74 | 1.74 | mean | 81 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bodies | 3.52 | 3.52 | 3.52 | mean | 81 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-attempt | 11.3 kB | 11.3 kB | 11.3 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-later | 23.8 kB | 23.8 kB | 23.8 kB | mean | 81 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-offline | 19.6 kB | 19.6 kB | 19.6 kB | mean | 81 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-online | 4.19 kB | 4.19 kB | 4.19 kB | mean | 81 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-later | 1.85 MB | 1.85 MB | 1.85 MB | mean | 81 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 1.84 MB | 1.84 MB | 1.84 MB | mean | 81 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-online | 3.2 kB | 3.2 kB | 3.2 kB | mean | 81 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator | 21.2 ms | 21.2 ms | 21.2 ms | median | 81 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 14.6 ms | 14.6 ms | 14.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 4.87 ms | 4.87 ms | 4.87 ms | median | 81 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-online | 16.4 ms | 16.4 ms | 16.4 ms | median | 81 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party | 4.47 s | 4.47 s | 4.47 s | median | 81 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-keygen | 3.98 s | 3.98 s | 3.98 s | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean | 4.16 s | 4.16 s | 4.16 s | median | 81 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 3.89 s | 3.89 s | 3.89 s | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 3.71 s | 3.71 s | 3.71 s | median | 81 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-online | 657 ms | 657 ms | 657 ms | median | 81 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-offline | 3.82 s | 3.82 s | 3.82 s | median | 81 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-online | 660 ms | 660 ms | 660 ms | median | 81 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>format-rate | 0.92 | 0.92 | 0.92 | mean | 88 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-later | 97.2 kB | 97.2 kB | 97.2 kB | mean | 81 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-offline | 96.9 kB | 96.9 kB | 96.9 kB | mean | 81 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-online | 246 B | 246 B | 246 B | mean | 81 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>kits-used | 6.74 | 6.74 | 6.74 | mean | 81 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>lists | 1.09 | 1.09 | 1.09 | mean | 81 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-online | 3.35 | 3.35 | 3.35 | mean | 81 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-online-p90 | 4 | 3 | 6 | p90 | 81 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store | 988 kB | 988 kB | 988 kB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store-pool | 380 kB | 380 kB | 380 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>test-rate | 0.624 | 0.624 | 0.624 | mean | 141 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-time | 99.8 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall | 4.58 s | 4.58 s | 4.58 s | median | 81 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-keygen | 4.05 s | 4.05 s | 4.05 s | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-offline | 3.9 s | 3.9 s | 3.9 s | median | 81 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-online | 682 ms | 682 ms | 682 ms | median | 81 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-online-p90 | 1.08 s | 590 ms | 1.52 s | p90 | 81 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = whitened, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>accept | 0.577 | 0.577 | 0.577 | mean | 137 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>attempts | 1.73 | 1.73 | 1.73 | mean | 79 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>attempts-used | 1.73 | 1.73 | 1.73 | mean | 79 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bodies | 3.42 | 3.42 | 3.42 | mean | 79 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-attempt | 11.3 kB | 11.3 kB | 11.3 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-later | 24.2 kB | 24.2 kB | 24.2 kB | mean | 79 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-offline | 20.1 kB | 20.1 kB | 20.1 kB | mean | 79 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>bytes-online | 4.06 kB | 4.06 kB | 4.06 kB | mean | 79 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-later | 1.89 MB | 1.89 MB | 1.89 MB | mean | 79 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-offline | 1.89 MB | 1.89 MB | 1.89 MB | mean | 79 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>coordinator-bytes-online | 3.09 kB | 3.09 kB | 3.09 kB | mean | 79 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator | 20.3 ms | 20.3 ms | 20.3 ms | median | 79 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-keygen | 14.4 ms | 14.4 ms | 14.4 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-offline | 4.38 ms | 4.38 ms | 4.38 ms | median | 79 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-coordinator-online | 15.9 ms | 15.9 ms | 15.9 ms | median | 79 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party | 685 ms | 685 ms | 685 ms | median | 79 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-keygen | 884 ms | 884 ms | 884 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean | 652 ms | 652 ms | 652 ms | median | 79 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-keygen | 862 ms | 862 ms | 862 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-offline | 603 ms | 603 ms | 603 ms | median | 79 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-mean-online | 71.7 ms | 71.7 ms | 71.7 ms | median | 79 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-offline | 613 ms | 613 ms | 613 ms | median | 79 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>cpu-party-online | 71.9 ms | 71.9 ms | 71.9 ms | median | 79 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>format-rate | 0.952 | 0.952 | 0.952 | mean | 83 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-later | 99.7 kB | 99.7 kB | 99.7 kB | mean | 79 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-offline | 99.5 kB | 99.5 kB | 99.5 kB | mean | 79 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>in-bytes-online | 238 B | 238 B | 238 B | mean | 79 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>kits-used | 6.57 | 6.57 | 6.57 | mean | 79 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 79 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-online | 3.24 | 3.24 | 3.24 | mean | 79 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 79 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>store | 988 kB | 988 kB | 988 kB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>store-pool | 379 kB | 379 kB | 379 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>test-rate | 0.606 | 0.606 | 0.606 | mean | 137 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>verify-time | 99.2 µs | 99.1 µs | 99.4 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall | 711 ms | 711 ms | 711 ms | median | 79 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-keygen | 903 ms | 903 ms | 903 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-offline | 622 ms | 622 ms | 622 ms | median | 79 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-online | 89.4 ms | 89.4 ms | 89.4 ms | median | 79 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-whitened-keygen-run"></a>wall-online-p90 | 127 ms | 80.6 ms | 209 ms | p90 | 79 |

<a id="t17-n19-f8-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 19, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n19-f8-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 175 kB | 175 kB | 175 kB | mean | 8 |
| <a id="wall-first-t17-n19-f8-rounds2-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 5.63 s | 5.61 s | 5.64 s | median | 8 |

<a id="t17-n19-f8-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 19, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n19-f8-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 126 kB | 126 kB | 126 kB | mean | 8 |
| <a id="wall-first-t17-n19-f8-rounds3-width3-ahead0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 5.37 s | 5.36 s | 5.38 s | median | 8 |

<a id="t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 19, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.486 | 0.486 | 0.486 | mean | 72 |
| <a id="attempts-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.06 | 2.06 | 2.06 | mean | 35 |
| <a id="attempts-used-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.06 | 2.06 | 2.06 | mean | 35 |
| <a id="bodies-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.57 | 4.57 | 4.57 | mean | 35 |
| <a id="bytes-attempt-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 35.5 kB | 35.5 kB | 35.5 kB | mean | 72 |
| <a id="bytes-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="bytes-later-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 82.4 kB | 82.4 kB | 82.4 kB | mean | 35 |
| <a id="bytes-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 73 kB | 73 kB | 73 kB | mean | 35 |
| <a id="bytes-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 9.37 kB | 9.37 kB | 9.37 kB | mean | 35 |
| <a id="coordinator-bytes-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.99 MB | 1.99 MB | 1.99 MB | mean | 35 |
| <a id="coordinator-bytes-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.98 MB | 1.98 MB | 1.98 MB | mean | 35 |
| <a id="coordinator-bytes-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.9 kB | 3.9 kB | 3.9 kB | mean | 35 |
| <a id="cpu-coordinator-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 19 ms | 19 ms | 19 ms | median | 35 |
| <a id="cpu-coordinator-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 25.8 ms | 25.8 ms | 25.8 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.54 ms | 4.54 ms | 4.54 ms | median | 35 |
| <a id="cpu-coordinator-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 14.4 ms | 14.4 ms | 14.4 ms | median | 35 |
| <a id="cpu-party-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 2.32 s | 2.32 s | 2.32 s | median | 35 |
| <a id="cpu-party-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 1.68 s | 1.68 s | 1.68 s | median | 1 |
| <a id="cpu-party-mean-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 2.29 s | 2.29 s | 2.29 s | median | 35 |
| <a id="cpu-party-mean-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 1.61 s | 1.61 s | 1.61 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 2.24 s | 2.24 s | 2.24 s | median | 35 |
| <a id="cpu-party-mean-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 57.6 ms | 57.6 ms | 57.6 ms | median | 35 |
| <a id="cpu-party-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 2.26 s | 2.26 s | 2.26 s | median | 35 |
| <a id="cpu-party-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 57.9 ms | 57.9 ms | 57.9 ms | median | 35 |
| <a id="format-rate-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.897 | 0.897 | 0.897 | mean | 39 |
| <a id="in-bytes-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 1.28 MB | 1.28 MB | 1.28 MB | mean | 1 |
| <a id="in-bytes-later-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 106 kB | 106 kB | mean | 35 |
| <a id="in-bytes-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 106 kB | 106 kB | 106 kB | mean | 35 |
| <a id="in-bytes-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 229 B | 229 B | 229 B | mean | 35 |
| <a id="kits-used-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 35 |
| <a id="lists-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.11 | 1.11 | 1.11 | mean | 35 |
| <a id="rounds-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.26 | 2.26 | 2.26 | mean | 35 |
| <a id="store-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 1.63 MB | 1.63 MB | 1.63 MB | mean | 1 |
| <a id="store-pool-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="test-rate-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.542 | 0.542 | 0.542 | mean | 72 |
| <a id="verify-bytes-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 2.38 s | 2.38 s | 2.38 s | median | 35 |
| <a id="wall-keygen-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="wall-offline-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 2.3 s | 2.3 s | 2.3 s | median | 35 |
| <a id="wall-online-t17-n19-f8-rounds2-width4-ahead0-length12-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 73.6 ms | 73.6 ms | 73.6 ms | median | 35 |

<a id="t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 19, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.438 | 0.438 | 0.438 | mean | 73 |
| <a id="attempts-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.28 | 2.28 | 2.28 | mean | 32 |
| <a id="attempts-used-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.28 | 2.28 | 2.28 | mean | 32 |
| <a id="bodies-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.56 | 3.56 | 3.56 | mean | 32 |
| <a id="bytes-attempt-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 23.8 kB | 23.8 kB | 23.8 kB | mean | 72 |
| <a id="bytes-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="bytes-later-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 58.1 kB | 58.1 kB | 58.1 kB | mean | 32 |
| <a id="bytes-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 53.6 kB | 53.6 kB | 53.6 kB | mean | 32 |
| <a id="bytes-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.45 kB | 4.45 kB | 4.45 kB | mean | 32 |
| <a id="coordinator-bytes-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.07 MB | 2.07 MB | 2.07 MB | mean | 32 |
| <a id="coordinator-bytes-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.06 MB | 2.06 MB | 2.06 MB | mean | 32 |
| <a id="coordinator-bytes-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.9 kB | 3.9 kB | 3.9 kB | mean | 32 |
| <a id="cpu-coordinator-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 21 ms | 21 ms | 21 ms | median | 32 |
| <a id="cpu-coordinator-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 33.5 ms | 33.5 ms | 33.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.99 ms | 4.99 ms | 4.99 ms | median | 32 |
| <a id="cpu-coordinator-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 16 ms | 16 ms | 16 ms | median | 32 |
| <a id="cpu-party-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 2.33 s | 2.33 s | 2.33 s | median | 32 |
| <a id="cpu-party-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 1.65 s | 1.65 s | 1.65 s | median | 1 |
| <a id="cpu-party-mean-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 2.28 s | 2.28 s | 2.28 s | median | 32 |
| <a id="cpu-party-mean-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 1.62 s | 1.62 s | 1.62 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 2.15 s | 2.15 s | 2.15 s | median | 32 |
| <a id="cpu-party-mean-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 143 ms | 143 ms | 143 ms | median | 32 |
| <a id="cpu-party-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 2.18 s | 2.18 s | 2.18 s | median | 32 |
| <a id="cpu-party-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 147 ms | 147 ms | 147 ms | median | 32 |
| <a id="format-rate-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 32 |
| <a id="in-bytes-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 1.28 MB | 1.28 MB | 1.28 MB | mean | 1 |
| <a id="in-bytes-later-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 111 kB | 111 kB | 111 kB | mean | 32 |
| <a id="in-bytes-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 111 kB | 111 kB | 111 kB | mean | 32 |
| <a id="in-bytes-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 230 B | 230 B | 230 B | mean | 32 |
| <a id="kits-used-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.56 | 6.56 | 6.56 | mean | 32 |
| <a id="lists-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 32 |
| <a id="rounds-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.19 | 3.19 | 3.19 | mean | 32 |
| <a id="store-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 1.63 MB | 1.63 MB | 1.63 MB | mean | 1 |
| <a id="store-pool-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 374 kB | 374 kB | 374 kB | mean | 1 |
| <a id="test-rate-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.438 | 0.438 | 0.438 | mean | 73 |
| <a id="verify-bytes-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 2.38 s | 2.38 s | 2.38 s | median | 32 |
| <a id="wall-keygen-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 1.7 s | 1.7 s | 1.7 s | median | 1 |
| <a id="wall-offline-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 2.21 s | 2.21 s | 2.21 s | median | 32 |
| <a id="wall-online-t17-n19-f8-rounds3-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 167 ms | 167 ms | 167 ms | median | 32 |

<a id="t17-n21-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 21, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n21-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 176 kB | 176 kB | 176 kB | mean | 1 |
| <a id="wall-first-t17-n21-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 15.9 s | 15.9 s | 15.9 s | median | 1 |

<a id="t17-n21-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 21, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n21-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 128 kB | 128 kB | 128 kB | mean | 1 |
| <a id="wall-first-t17-n21-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 17.9 s | 17.9 s | 17.9 s | median | 1 |

<a id="t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 21, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.405 | 0.405 | 0.405 | mean | 37 |
| <a id="attempts-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.47 | 2.47 | 2.47 | mean | 15 |
| <a id="attempts-used-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.47 | 2.47 | 2.47 | mean | 15 |
| <a id="bodies-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.8 | 4.8 | 4.8 | mean | 15 |
| <a id="bytes-attempt-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 27 kB | 27 kB | 27 kB | mean | 35 |
| <a id="bytes-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 3.52 MB | 3.52 MB | 3.52 MB | mean | 1 |
| <a id="bytes-later-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 72.7 kB | 72.7 kB | 72.7 kB | mean | 15 |
| <a id="bytes-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 63 kB | 63 kB | 63 kB | mean | 15 |
| <a id="bytes-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 9.77 kB | 9.77 kB | 9.77 kB | mean | 15 |
| <a id="coordinator-bytes-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 74.5 MB | 74.5 MB | 74.5 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.53 MB | 2.53 MB | 2.53 MB | mean | 15 |
| <a id="coordinator-bytes-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.53 MB | 2.53 MB | 2.53 MB | mean | 15 |
| <a id="coordinator-bytes-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.74 kB | 3.74 kB | 3.74 kB | mean | 15 |
| <a id="cpu-coordinator-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 21 ms | 21 ms | 21 ms | median | 15 |
| <a id="cpu-coordinator-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 69.7 ms | 69.7 ms | 69.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.89 ms | 5.89 ms | 5.89 ms | median | 15 |
| <a id="cpu-coordinator-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.1 ms | 15.1 ms | 15.1 ms | median | 15 |
| <a id="cpu-party-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 7.49 s | 7.49 s | 7.49 s | median | 15 |
| <a id="cpu-party-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 5.37 s | 5.37 s | 5.37 s | median | 1 |
| <a id="cpu-party-mean-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 7.38 s | 7.38 s | 7.38 s | median | 15 |
| <a id="cpu-party-mean-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 5.24 s | 5.24 s | 5.24 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 7.27 s | 7.27 s | 7.27 s | median | 15 |
| <a id="cpu-party-mean-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 136 ms | 136 ms | 136 ms | median | 15 |
| <a id="cpu-party-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 7.35 s | 7.35 s | 7.35 s | median | 15 |
| <a id="cpu-party-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 138 ms | 138 ms | 138 ms | median | 15 |
| <a id="format-rate-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.938 | 0.938 | 0.938 | mean | 16 |
| <a id="in-bytes-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 3.55 MB | 3.55 MB | 3.55 MB | mean | 1 |
| <a id="in-bytes-later-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 122 kB | 122 kB | 122 kB | mean | 15 |
| <a id="in-bytes-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 122 kB | 122 kB | 122 kB | mean | 15 |
| <a id="in-bytes-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 220 B | 220 B | 220 B | mean | 15 |
| <a id="kits-used-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 15 |
| <a id="lists-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.07 | 1.07 | 1.07 | mean | 15 |
| <a id="rounds-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 1 |
| <a id="rounds-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.27 | 2.27 | 2.27 | mean | 15 |
| <a id="store-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 4.39 MB | 4.39 MB | 4.39 MB | mean | 1 |
| <a id="store-pool-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 447 kB | 447 kB | 447 kB | mean | 1 |
| <a id="test-rate-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.432 | 0.432 | 0.432 | mean | 37 |
| <a id="verify-bytes-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.4 µs | 99.8 µs | median | 1984 |
| <a id="wall-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 7.52 s | 7.52 s | 7.52 s | median | 15 |
| <a id="wall-keygen-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 5.56 s | 5.56 s | 5.56 s | median | 1 |
| <a id="wall-offline-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 7.37 s | 7.37 s | 7.37 s | median | 15 |
| <a id="wall-online-t17-n21-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 156 ms | 156 ms | 156 ms | median | 15 |

<a id="t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 21, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.618 | 0.618 | 0.618 | mean | 34 |
| <a id="attempts-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.62 | 1.62 | 1.62 | mean | 21 |
| <a id="attempts-used-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.62 | 1.62 | 1.62 | mean | 21 |
| <a id="bodies-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.14 | 3.14 | 3.14 | mean | 21 |
| <a id="bytes-attempt-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 16.4 kB | 16.4 kB | 16.4 kB | mean | 35 |
| <a id="bytes-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 3.52 MB | 3.52 MB | 3.52 MB | mean | 1 |
| <a id="bytes-later-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 31.4 kB | 31.4 kB | 31.4 kB | mean | 21 |
| <a id="bytes-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 27.3 kB | 27.3 kB | 27.3 kB | mean | 21 |
| <a id="bytes-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.03 kB | 4.03 kB | 4.03 kB | mean | 21 |
| <a id="coordinator-bytes-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 74.5 MB | 74.5 MB | 74.5 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.73 MB | 1.73 MB | 1.73 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.72 MB | 1.72 MB | 1.72 MB | mean | 21 |
| <a id="coordinator-bytes-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.97 kB | 3.97 kB | 3.97 kB | mean | 21 |
| <a id="cpu-coordinator-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 21.6 ms | 21.6 ms | 21.6 ms | median | 21 |
| <a id="cpu-coordinator-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 91.5 ms | 91.5 ms | 91.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.7 ms | 4.7 ms | 4.7 ms | median | 21 |
| <a id="cpu-coordinator-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 16.9 ms | 16.9 ms | 16.9 ms | median | 21 |
| <a id="cpu-party-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 5.06 s | 5.06 s | 5.06 s | median | 21 |
| <a id="cpu-party-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 5.36 s | 5.36 s | 5.36 s | median | 1 |
| <a id="cpu-party-mean-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 4.91 s | 4.91 s | 4.91 s | median | 21 |
| <a id="cpu-party-mean-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 5.27 s | 5.27 s | 5.27 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 4.62 s | 4.62 s | 4.62 s | median | 21 |
| <a id="cpu-party-mean-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 361 ms | 361 ms | 361 ms | median | 21 |
| <a id="cpu-party-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 4.71 s | 4.71 s | 4.71 s | median | 21 |
| <a id="cpu-party-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 364 ms | 364 ms | 364 ms | median | 21 |
| <a id="format-rate-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.955 | 0.955 | 0.955 | mean | 22 |
| <a id="in-bytes-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 3.55 MB | 3.55 MB | 3.55 MB | mean | 1 |
| <a id="in-bytes-later-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 83.2 kB | 83.2 kB | 83.2 kB | mean | 21 |
| <a id="in-bytes-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 83 kB | 83 kB | 83 kB | mean | 21 |
| <a id="in-bytes-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 234 B | 234 B | 234 B | mean | 21 |
| <a id="kits-used-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.29 | 6.29 | 6.29 | mean | 21 |
| <a id="lists-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 21 |
| <a id="rounds-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 1 |
| <a id="rounds-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.14 | 3.14 | 3.14 | mean | 21 |
| <a id="store-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 4.39 MB | 4.39 MB | 4.39 MB | mean | 1 |
| <a id="store-pool-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 368 kB | 368 kB | 368 kB | mean | 1 |
| <a id="test-rate-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.647 | 0.647 | 0.647 | mean | 34 |
| <a id="verify-bytes-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.5 µs | 99.3 µs | 99.7 µs | median | 1984 |
| <a id="wall-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 5.11 s | 5.11 s | 5.11 s | median | 21 |
| <a id="wall-keygen-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 5.49 s | 5.49 s | 5.49 s | median | 1 |
| <a id="wall-offline-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 4.72 s | 4.72 s | 4.72 s | median | 21 |
| <a id="wall-online-t17-n21-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 387 ms | 387 ms | 387 ms | median | 21 |

<a id="t17-n23-f8-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 23, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n23-f8-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 173 kB | 173 kB | 173 kB | mean | 1 |
| <a id="wall-first-t17-n23-f8-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 41.1 s | 41.1 s | 41.1 s | median | 1 |

<a id="t17-n23-f8-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 23, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n23-f8-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 130 kB | 130 kB | 130 kB | mean | 1 |
| <a id="wall-first-t17-n23-f8-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 56.2 s | 56.2 s | 56.2 s | median | 1 |

<a id="t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 23, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.515 | 0.515 | 0.515 | mean | 33 |
| <a id="attempts-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.94 | 1.94 | 1.94 | mean | 17 |
| <a id="attempts-used-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.94 | 1.94 | 1.94 | mean | 17 |
| <a id="bodies-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.94 | 4.94 | 4.94 | mean | 17 |
| <a id="bytes-attempt-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 22.1 kB | 22.1 kB | 22.1 kB | mean | 35 |
| <a id="bytes-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 9.09 MB | 9.09 MB | 9.09 MB | mean | 1 |
| <a id="bytes-later-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 55.5 kB | 55.5 kB | 55.5 kB | mean | 17 |
| <a id="bytes-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 45.4 kB | 45.4 kB | 45.4 kB | mean | 17 |
| <a id="bytes-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 10.1 kB | 10.1 kB | 10.1 kB | mean | 17 |
| <a id="coordinator-bytes-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 208 MB | 208 MB | 208 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.49 MB | 2.49 MB | 2.49 MB | mean | 17 |
| <a id="coordinator-bytes-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.48 MB | 2.48 MB | 2.48 MB | mean | 17 |
| <a id="coordinator-bytes-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 4.12 kB | 4.12 kB | 4.12 kB | mean | 17 |
| <a id="cpu-coordinator-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 19.7 ms | 19.7 ms | 19.7 ms | median | 17 |
| <a id="cpu-coordinator-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 268 ms | 268 ms | 268 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.05 ms | 5.05 ms | 5.05 ms | median | 17 |
| <a id="cpu-coordinator-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 14.7 ms | 14.7 ms | 14.7 ms | median | 17 |
| <a id="cpu-party-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 17.4 s | 17.4 s | 17.4 s | median | 17 |
| <a id="cpu-party-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 15 s | 15 s | 15 s | median | 1 |
| <a id="cpu-party-mean-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 17.2 s | 17.2 s | 17.2 s | median | 17 |
| <a id="cpu-party-mean-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 14.7 s | 14.7 s | 14.7 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 16.9 s | 16.9 s | 16.9 s | median | 17 |
| <a id="cpu-party-mean-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 362 ms | 362 ms | 362 ms | median | 17 |
| <a id="cpu-party-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 17.1 s | 17.1 s | 17.1 s | median | 17 |
| <a id="cpu-party-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 365 ms | 365 ms | 365 ms | median | 17 |
| <a id="format-rate-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.85 | 0.85 | 0.85 | mean | 20 |
| <a id="in-bytes-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 9.07 MB | 9.07 MB | 9.07 MB | mean | 1 |
| <a id="in-bytes-later-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 109 kB | 109 kB | 109 kB | mean | 17 |
| <a id="in-bytes-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 109 kB | 109 kB | 109 kB | mean | 17 |
| <a id="in-bytes-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 243 B | 243 B | 243 B | mean | 17 |
| <a id="kits-used-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 17 |
| <a id="lists-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1.18 | 1.18 | 1.18 | mean | 17 |
| <a id="rounds-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 72 | 72 | 72 | mean | 1 |
| <a id="rounds-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.41 | 2.41 | 2.41 | mean | 17 |
| <a id="store-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 10.8 MB | 10.8 MB | 10.8 MB | mean | 1 |
| <a id="store-pool-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store-pool | 448 kB | 448 kB | 448 kB | mean | 1 |
| <a id="test-rate-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.606 | 0.606 | 0.606 | mean | 33 |
| <a id="verify-bytes-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 17.6 s | 17.6 s | 17.6 s | median | 17 |
| <a id="wall-keygen-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 15.4 s | 15.4 s | 15.4 s | median | 1 |
| <a id="wall-offline-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 17.2 s | 17.2 s | 17.2 s | median | 17 |
| <a id="wall-online-t17-n23-f8-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 389 ms | 389 ms | 389 ms | median | 17 |

<a id="t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 23, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.424 | 0.424 | 0.424 | mean | 33 |
| <a id="attempts-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.36 | 2.36 | 2.36 | mean | 14 |
| <a id="attempts-used-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.36 | 2.36 | 2.36 | mean | 14 |
| <a id="bodies-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.07 | 4.07 | 4.07 | mean | 14 |
| <a id="bytes-attempt-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 13 kB | 13 kB | 13 kB | mean | 35 |
| <a id="bytes-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 9.09 MB | 9.09 MB | 9.09 MB | mean | 1 |
| <a id="bytes-later-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 37.7 kB | 37.7 kB | 37.7 kB | mean | 14 |
| <a id="bytes-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 32.6 kB | 32.6 kB | 32.6 kB | mean | 14 |
| <a id="bytes-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.09 kB | 5.09 kB | 5.09 kB | mean | 14 |
| <a id="coordinator-bytes-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 208 MB | 208 MB | 208 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.88 MB | 2.88 MB | 2.88 MB | mean | 14 |
| <a id="coordinator-bytes-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.87 MB | 2.87 MB | 2.87 MB | mean | 14 |
| <a id="coordinator-bytes-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 4.43 kB | 4.43 kB | 4.43 kB | mean | 14 |
| <a id="cpu-coordinator-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 26.3 ms | 26.3 ms | 26.3 ms | median | 14 |
| <a id="cpu-coordinator-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 244 ms | 244 ms | 244 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 7.9 ms | 7.9 ms | 7.9 ms | median | 14 |
| <a id="cpu-coordinator-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 18.4 ms | 18.4 ms | 18.4 ms | median | 14 |
| <a id="cpu-party-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 19.4 s | 19.4 s | 19.4 s | median | 14 |
| <a id="cpu-party-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 15.5 s | 15.5 s | 15.5 s | median | 1 |
| <a id="cpu-party-mean-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 19 s | 19 s | 19 s | median | 14 |
| <a id="cpu-party-mean-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 15 s | 15 s | 15 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 18.2 s | 18.2 s | 18.2 s | median | 14 |
| <a id="cpu-party-mean-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 1.1 s | 1.1 s | 1.1 s | median | 14 |
| <a id="cpu-party-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 18.3 s | 18.3 s | 18.3 s | median | 14 |
| <a id="cpu-party-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 1.1 s | 1.1 s | 1.1 s | median | 14 |
| <a id="format-rate-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.875 | 0.875 | 0.875 | mean | 16 |
| <a id="in-bytes-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 9.07 MB | 9.07 MB | 9.07 MB | mean | 1 |
| <a id="in-bytes-later-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 126 kB | 126 kB | 126 kB | mean | 14 |
| <a id="in-bytes-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 126 kB | 126 kB | 126 kB | mean | 14 |
| <a id="in-bytes-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 260 B | 260 B | 260 B | mean | 14 |
| <a id="kits-used-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 7.5 | 7.5 | 7.5 | mean | 14 |
| <a id="lists-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1.14 | 1.14 | 1.14 | mean | 14 |
| <a id="rounds-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 1 |
| <a id="rounds-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.64 | 3.64 | 3.64 | mean | 14 |
| <a id="store-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 10.8 MB | 10.8 MB | 10.8 MB | mean | 1 |
| <a id="store-pool-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store-pool | 364 kB | 364 kB | 364 kB | mean | 1 |
| <a id="test-rate-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.485 | 0.485 | 0.485 | mean | 33 |
| <a id="verify-bytes-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.9 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 19.6 s | 19.6 s | 19.6 s | median | 14 |
| <a id="wall-keygen-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 16.1 s | 16.1 s | 16.1 s | median | 1 |
| <a id="wall-offline-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 18.4 s | 18.4 s | 18.4 s | median | 14 |
| <a id="wall-online-t17-n23-f8-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 1.14 s | 1.14 s | 1.14 s | median | 14 |

<a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, degree = 10

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>bytes-first | 215 kB | 171 kB | 344 kB | mean | 8 |
| <a id="wall-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>wall-first | 3.69 s | 3.67 s | 4.61 s | median | 8 |

<a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, degree = 10

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>bytes-first | 145 kB | 130 kB | 246 kB | mean | 8 |
| <a id="wall-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>wall-first | 4.68 s | 4.65 s | 4.69 s | median | 8 |

<a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>bytes-first | 134 kB | 134 kB | 134 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>wall-first | 76 s | 76 s | 76 s | median | 1 |

<a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>bytes-first | 89.5 kB | 89.5 kB | 89.5 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run"></a>wall-first | 73.1 s | 73.1 s | 73.1 s | median | 1 |

<a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, degree = 10

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>accept | 0.536 | 0.536 | 0.536 | mean | 140 |
| <a id="attempts-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts | 1.87 | 1.87 | 1.87 | mean | 75 |
| <a id="attempts-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts-used | 1.87 | 1.87 | 1.87 | mean | 75 |
| <a id="bodies-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bodies | 4.27 | 4.27 | 4.27 | mean | 75 |
| <a id="bytes-attempt-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-attempt | 26.8 kB | 26.8 kB | 26.8 kB | mean | 140 |
| <a id="bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-keygen | 1.24 MB | 1.24 MB | 1.24 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-later | 58.7 kB | 58.7 kB | 58.7 kB | mean | 75 |
| <a id="bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-offline | 50 kB | 50 kB | 50 kB | mean | 75 |
| <a id="bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-online | 8.72 kB | 8.72 kB | 8.72 kB | mean | 75 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-keygen | 27.2 MB | 27.2 MB | 27.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-later | 2.35 MB | 2.35 MB | 2.35 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-offline | 2.35 MB | 2.35 MB | 2.35 MB | mean | 75 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-online | 3.5 kB | 3.5 kB | 3.5 kB | mean | 75 |
| <a id="cpu-coordinator-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator | 20.7 ms | 20.7 ms | 20.7 ms | median | 75 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-keygen | 261 ms | 261 ms | 261 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-offline | 7.55 ms | 7.55 ms | 7.55 ms | median | 75 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-online | 13.1 ms | 13.1 ms | 13.1 ms | median | 75 |
| <a id="cpu-party-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party | 1.27 s | 1.27 s | 1.27 s | median | 75 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-keygen | 1.63 s | 1.63 s | 1.63 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean | 1.09 s | 1.09 s | 1.09 s | median | 75 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-keygen | 1.42 s | 1.42 s | 1.42 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-offline | 1.07 s | 1.07 s | 1.07 s | median | 75 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-online | 25.3 ms | 25.3 ms | 25.3 ms | median | 75 |
| <a id="cpu-party-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-offline | 1.24 s | 1.24 s | 1.24 s | median | 75 |
| <a id="cpu-party-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-online | 25.6 ms | 25.6 ms | 25.6 ms | median | 75 |
| <a id="format-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>format-rate | 1 | 1 | 1 | mean | 75 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-keygen | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-later | 96.9 kB | 96.9 kB | 96.9 kB | mean | 75 |
| <a id="in-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-offline | 96.7 kB | 96.7 kB | 96.7 kB | mean | 75 |
| <a id="in-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-online | 206 B | 206 B | 206 B | mean | 75 |
| <a id="kits-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>kits-used | 0 | 0 | 0 | mean | 75 |
| <a id="lists-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>lists | 1 | 1 | 1 | mean | 75 |
| <a id="rounds-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-keygen | 35 | 35 | 35 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online | 2.07 | 2.07 | 2.07 | mean | 75 |
| <a id="rounds-online-p90-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 75 |
| <a id="store-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store | 1.65 MB | 1.65 MB | 1.65 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store-pool | 293 kB | 293 kB | 293 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>test-rate | 0.536 | 0.536 | 0.536 | mean | 140 |
| <a id="verify-bytes-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-time | 99.8 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall | 1.29 s | 1.29 s | 1.29 s | median | 75 |
| <a id="wall-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-keygen | 2.07 s | 2.07 s | 2.07 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-offline | 1.25 s | 1.25 s | 1.25 s | median | 75 |
| <a id="wall-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online | 39.4 ms | 39.4 ms | 39.4 ms | median | 75 |
| <a id="wall-online-p90-t17-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online-p90 | 39.7 ms | 36.8 ms | 88.6 ms | p90 | 75 |

<a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>accept | 0.493 | 0.493 | 0.493 | mean | 144 |
| <a id="attempts-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts | 2.03 | 2.03 | 2.03 | mean | 71 |
| <a id="attempts-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2.03 | 2.03 | 2.03 | mean | 71 |
| <a id="bodies-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bodies | 4.06 | 4.06 | 4.06 | mean | 71 |
| <a id="bytes-attempt-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 17.8 kB | 17.8 kB | 17.8 kB | mean | 144 |
| <a id="bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 44.4 kB | 44.4 kB | 44.4 kB | mean | 71 |
| <a id="bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 36.1 kB | 36.1 kB | 36.1 kB | mean | 71 |
| <a id="bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 8.32 kB | 8.32 kB | 8.32 kB | mean | 71 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.96 MB | 2.96 MB | 2.96 MB | mean | 71 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.96 MB | 2.96 MB | 2.96 MB | mean | 71 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.49 kB | 3.49 kB | 3.49 kB | mean | 71 |
| <a id="cpu-coordinator-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 19.2 ms | 19.2 ms | 19.2 ms | median | 71 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 623 ms | 623 ms | 623 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 6.28 ms | 6.28 ms | 6.28 ms | median | 71 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 12.9 ms | 12.9 ms | 12.9 ms | median | 71 |
| <a id="cpu-party-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 30.9 s | 30.9 s | 30.9 s | median | 71 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 38.2 s | 38.2 s | 38.2 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 30.4 s | 30.4 s | 30.4 s | median | 71 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 37.2 s | 37.2 s | 37.2 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 29.9 s | 29.9 s | 29.9 s | median | 71 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 714 ms | 714 ms | 714 ms | median | 71 |
| <a id="cpu-party-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 30.2 s | 30.2 s | 30.2 s | median | 71 |
| <a id="cpu-party-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 724 ms | 724 ms | 724 ms | median | 71 |
| <a id="format-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 71 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 119 kB | 119 kB | 119 kB | mean | 71 |
| <a id="in-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 118 kB | 118 kB | 118 kB | mean | 71 |
| <a id="in-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 205 B | 205 B | 205 B | mean | 71 |
| <a id="kits-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>kits-used | 0 | 0 | 0 | mean | 71 |
| <a id="lists-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 71 |
| <a id="rounds-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 2.01 | 2.01 | 2.01 | mean | 71 |
| <a id="rounds-online-p90-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 2 | 2 | 3 | p90 | 71 |
| <a id="store-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store-pool | 461 kB | 461 kB | 461 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.493 | 0.493 | 0.493 | mean | 144 |
| <a id="verify-bytes-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall | 31.4 s | 31.4 s | 31.4 s | median | 71 |
| <a id="wall-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 38.9 s | 38.9 s | 38.9 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 30.6 s | 30.6 s | 30.6 s | median | 71 |
| <a id="wall-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online | 763 ms | 763 ms | 763 ms | median | 71 |
| <a id="wall-online-p90-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 790 ms | 755 ms | 881 ms | p90 | 71 |

<a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, degree = 10

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>accept | 0.633 | 0.633 | 0.633 | mean | 139 |
| <a id="attempts-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts | 1.58 | 1.58 | 1.58 | mean | 88 |
| <a id="attempts-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts-used | 1.58 | 1.58 | 1.58 | mean | 88 |
| <a id="bodies-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bodies | 3.17 | 3.17 | 3.17 | mean | 88 |
| <a id="bytes-attempt-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-attempt | 17.3 kB | 17.3 kB | 17.3 kB | mean | 140 |
| <a id="bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-keygen | 1.24 MB | 1.24 MB | 1.24 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-later | 28.9 kB | 28.9 kB | 28.9 kB | mean | 88 |
| <a id="bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-offline | 27.4 kB | 27.4 kB | 27.4 kB | mean | 88 |
| <a id="bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-online | 4.04 kB | 4.04 kB | 4.04 kB | mean | 88 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-keygen | 27.2 MB | 27.2 MB | 27.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-later | 1.91 MB | 1.91 MB | 1.91 MB | mean | 88 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-offline | 1.91 MB | 1.91 MB | 1.91 MB | mean | 88 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-online | 3.87 kB | 3.87 kB | 3.87 kB | mean | 88 |
| <a id="cpu-coordinator-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator | 23.5 ms | 23.5 ms | 23.5 ms | median | 88 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-keygen | 270 ms | 270 ms | 270 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-offline | 6.9 ms | 6.9 ms | 6.9 ms | median | 88 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-online | 16.6 ms | 16.6 ms | 16.6 ms | median | 88 |
| <a id="cpu-party-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party | 1.05 s | 1.05 s | 1.05 s | median | 88 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-keygen | 3.39 s | 3.39 s | 3.39 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean | 903 ms | 903 ms | 903 ms | median | 88 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-keygen | 2.96 s | 2.96 s | 2.96 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-offline | 866 ms | 866 ms | 866 ms | median | 88 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-online | 54.4 ms | 54.4 ms | 54.4 ms | median | 88 |
| <a id="cpu-party-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-offline | 993 ms | 993 ms | 993 ms | median | 88 |
| <a id="cpu-party-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-online | 55.7 ms | 55.7 ms | 55.7 ms | median | 88 |
| <a id="format-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>format-rate | 0.989 | 0.989 | 0.989 | mean | 89 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-keygen | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-later | 78.9 kB | 78.9 kB | 78.9 kB | mean | 88 |
| <a id="in-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-offline | 78.7 kB | 78.7 kB | 78.7 kB | mean | 88 |
| <a id="in-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-online | 228 B | 228 B | 228 B | mean | 88 |
| <a id="kits-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>kits-used | 6.2 | 6.2 | 6.2 | mean | 88 |
| <a id="lists-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>lists | 1.01 | 1.01 | 1.01 | mean | 88 |
| <a id="rounds-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-keygen | 35 | 35 | 35 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online | 3.08 | 3.08 | 3.08 | mean | 88 |
| <a id="rounds-online-p90-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online-p90 | 3 | 3 | 4 | p90 | 88 |
| <a id="store-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store | 1.65 MB | 1.65 MB | 1.65 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store-pool | 260 kB | 260 kB | 260 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>test-rate | 0.64 | 0.64 | 0.64 | mean | 139 |
| <a id="verify-bytes-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall | 1.09 s | 1.09 s | 1.09 s | median | 88 |
| <a id="wall-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-keygen | 3.85 s | 3.85 s | 3.85 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-offline | 1.02 s | 1.02 s | 1.02 s | median | 88 |
| <a id="wall-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online | 74.6 ms | 74.6 ms | 74.6 ms | median | 88 |
| <a id="wall-online-p90-t17-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online-p90 | 83.3 ms | 68.2 ms | 196 ms | p90 | 88 |

<a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>accept | 0.606 | 0.606 | 0.606 | mean | 287 |
| <a id="attempts-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.65 | 1.65 | 1.65 | mean | 174 |
| <a id="attempts-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.65 | 1.65 | 1.65 | mean | 174 |
| <a id="bodies-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.22 | 3.22 | 3.22 | mean | 174 |
| <a id="bytes-attempt-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 9.77 kB | 9.77 kB | 9.77 kB | mean | 288 |
| <a id="bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 20.3 kB | 20.3 kB | 20.3 kB | mean | 174 |
| <a id="bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 16.2 kB | 16.2 kB | 16.2 kB | mean | 174 |
| <a id="bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.1 kB | 4.1 kB | 4.1 kB | mean | 174 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.33 MB | 2.33 MB | 2.33 MB | mean | 174 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.32 MB | 2.32 MB | 2.32 MB | mean | 174 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.92 kB | 3.92 kB | 3.92 kB | mean | 174 |
| <a id="cpu-coordinator-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 21.3 ms | 21.3 ms | 21.3 ms | median | 174 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 631 ms | 631 ms | 631 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.92 ms | 5.92 ms | 5.92 ms | median | 174 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 174 |
| <a id="cpu-party-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 20.5 s | 20.5 s | 20.5 s | median | 174 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 39.4 s | 39.4 s | 39.4 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 19.7 s | 19.7 s | 19.7 s | median | 174 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 38.4 s | 38.4 s | 38.4 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 18.3 s | 18.3 s | 18.3 s | median | 174 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 2.06 s | 2.06 s | 2.06 s | median | 174 |
| <a id="cpu-party-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 18.4 s | 18.4 s | 18.4 s | median | 174 |
| <a id="cpu-party-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 2.09 s | 2.09 s | 2.09 s | median | 174 |
| <a id="format-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.978 | 0.978 | 0.978 | mean | 178 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93.1 kB | 93.1 kB | 93.1 kB | mean | 174 |
| <a id="in-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 92.9 kB | 92.9 kB | 92.9 kB | mean | 174 |
| <a id="in-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 230 B | 230 B | 230 B | mean | 174 |
| <a id="kits-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.29 | 6.29 | 6.29 | mean | 174 |
| <a id="lists-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 174 |
| <a id="rounds-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 8 |
| <a id="rounds-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.12 | 3.12 | 3.12 | mean | 174 |
| <a id="rounds-online-p90-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 174 |
| <a id="store-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store-pool | 381 kB | 381 kB | 381 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.62 | 0.62 | 0.62 | mean | 287 |
| <a id="verify-bytes-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall | 20.8 s | 20.8 s | 20.8 s | median | 174 |
| <a id="wall-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 40.1 s | 40.1 s | 40.1 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 18.6 s | 18.6 s | 18.6 s | median | 174 |
| <a id="wall-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online | 2.16 s | 2.16 s | 2.16 s | median | 174 |
| <a id="wall-online-p90-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 2.4 s | 2.01 s | 4.04 s | p90 | 174 |

<a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = keccak, keygen = run

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>accept | 0.417 | 0.417 | 0.417 | mean | 36 |
| <a id="attempts-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>attempts | 2.4 | 2.4 | 2.4 | mean | 15 |
| <a id="attempts-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>attempts-used | 2.4 | 2.4 | 2.4 | mean | 15 |
| <a id="bodies-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bodies | 3.8 | 3.8 | 3.8 | mean | 15 |
| <a id="bytes-attempt-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-attempt | 9.77 kB | 9.77 kB | 9.77 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-later | 28.2 kB | 28.2 kB | 28.2 kB | mean | 15 |
| <a id="bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-offline | 23.4 kB | 23.4 kB | 23.4 kB | mean | 15 |
| <a id="bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-online | 4.75 kB | 4.75 kB | 4.75 kB | mean | 15 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-later | 3.37 MB | 3.37 MB | 3.37 MB | mean | 15 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 3.36 MB | 3.36 MB | 3.36 MB | mean | 15 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-online | 4.13 kB | 4.13 kB | 4.13 kB | mean | 15 |
| <a id="cpu-coordinator-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator | 25.7 ms | 25.7 ms | 25.7 ms | median | 15 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 620 ms | 620 ms | 620 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 8.59 ms | 8.59 ms | 8.59 ms | median | 15 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-online | 17.1 ms | 17.1 ms | 17.1 ms | median | 15 |
| <a id="cpu-party-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party | 242 s | 242 s | 242 s | median | 15 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-keygen | 177 s | 177 s | 177 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean | 225 s | 225 s | 225 s | median | 15 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 175 s | 175 s | 175 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 204 s | 204 s | 204 s | median | 15 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-online | 30 s | 30 s | 30 s | median | 15 |
| <a id="cpu-party-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-offline | 212 s | 212 s | 212 s | median | 15 |
| <a id="cpu-party-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-online | 30.1 s | 30.1 s | 30.1 s | median | 15 |
| <a id="format-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>format-rate | 0.938 | 0.938 | 0.938 | mean | 16 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-later | 135 kB | 135 kB | 135 kB | mean | 15 |
| <a id="in-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-offline | 135 kB | 135 kB | 135 kB | mean | 15 |
| <a id="in-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-online | 243 B | 243 B | 243 B | mean | 15 |
| <a id="kits-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>kits-used | 7 | 7 | 7 | mean | 15 |
| <a id="lists-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>lists | 1.07 | 1.07 | 1.07 | mean | 15 |
| <a id="rounds-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-online | 3.4 | 3.4 | 3.4 | mean | 15 |
| <a id="store-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>store-pool | 373 kB | 373 kB | 373 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>test-rate | 0.444 | 0.444 | 0.444 | mean | 36 |
| <a id="verify-bytes-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall | 243 s | 243 s | 243 s | median | 15 |
| <a id="wall-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-keygen | 180 s | 180 s | 180 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-offline | 212 s | 212 s | 212 s | median | 15 |
| <a id="wall-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-online | 30.5 s | 30.5 s | 30.5 s | median | 15 |

<a id="t21-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>

## t = 21, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, degree = 10

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t21-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>bytes-first | 203 kB | 182 kB | 354 kB | mean | 8 |
| <a id="wall-first-t21-n25-f8-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>wall-first | 4.02 s | 4 s | 4.04 s | median | 8 |

<a id="t21-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>

## t = 21, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, degree = 10

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t21-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>bytes-first | 129 kB | 129 kB | 131 kB | mean | 8 |
| <a id="wall-first-t21-n25-f8-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-degree10"></a>wall-first | 4.87 s | 4.86 s | 4.99 s | median | 8 |

<a id="t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>

## t = 21, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, degree = 10

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>accept | 0.472 | 0.472 | 0.472 | mean | 142 |
| <a id="attempts-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts | 2.12 | 2.12 | 2.12 | mean | 67 |
| <a id="attempts-used-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts-used | 2.12 | 2.12 | 2.12 | mean | 67 |
| <a id="bodies-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bodies | 4.48 | 4.48 | 4.48 | mean | 67 |
| <a id="bytes-attempt-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-attempt | 27.7 kB | 27.7 kB | 27.7 kB | mean | 140 |
| <a id="bytes-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-keygen | 899 kB | 899 kB | 899 kB | mean | 1 |
| <a id="bytes-later-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-later | 68.2 kB | 68.2 kB | 68.2 kB | mean | 67 |
| <a id="bytes-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-offline | 57.8 kB | 57.8 kB | 57.8 kB | mean | 67 |
| <a id="bytes-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-online | 10.4 kB | 10.4 kB | 10.4 kB | mean | 67 |
| <a id="coordinator-bytes-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-keygen | 20 MB | 20 MB | 20 MB | mean | 1 |
| <a id="coordinator-bytes-later-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-later | 2.68 MB | 2.68 MB | 2.68 MB | mean | 67 |
| <a id="coordinator-bytes-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-offline | 2.67 MB | 2.67 MB | 2.67 MB | mean | 67 |
| <a id="coordinator-bytes-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-online | 4.53 kB | 4.53 kB | 4.53 kB | mean | 67 |
| <a id="cpu-coordinator-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator | 21.6 ms | 21.6 ms | 21.6 ms | median | 67 |
| <a id="cpu-coordinator-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-keygen | 60.6 ms | 60.6 ms | 60.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-offline | 6.15 ms | 6.15 ms | 6.15 ms | median | 67 |
| <a id="cpu-coordinator-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 67 |
| <a id="cpu-party-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party | 1.55 s | 1.55 s | 1.55 s | median | 67 |
| <a id="cpu-party-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-keygen | 1.24 s | 1.24 s | 1.24 s | median | 1 |
| <a id="cpu-party-mean-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean | 1.39 s | 1.39 s | 1.39 s | median | 67 |
| <a id="cpu-party-mean-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-keygen | 1.08 s | 1.08 s | 1.08 s | median | 1 |
| <a id="cpu-party-mean-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-offline | 1.36 s | 1.36 s | 1.36 s | median | 67 |
| <a id="cpu-party-mean-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-online | 38.4 ms | 38.4 ms | 38.4 ms | median | 67 |
| <a id="cpu-party-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-offline | 1.55 s | 1.55 s | 1.55 s | median | 67 |
| <a id="cpu-party-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-online | 38.9 ms | 38.9 ms | 38.9 ms | median | 67 |
| <a id="format-rate-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>format-rate | 0.957 | 0.957 | 0.957 | mean | 70 |
| <a id="in-bytes-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-keygen | 902 kB | 902 kB | 902 kB | mean | 1 |
| <a id="in-bytes-later-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-later | 108 kB | 108 kB | 108 kB | mean | 67 |
| <a id="in-bytes-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-offline | 108 kB | 108 kB | 108 kB | mean | 67 |
| <a id="in-bytes-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-online | 216 B | 216 B | 216 B | mean | 67 |
| <a id="kits-used-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>kits-used | 0 | 0 | 0 | mean | 67 |
| <a id="lists-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>lists | 1.04 | 1.04 | 1.04 | mean | 67 |
| <a id="rounds-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online | 2.16 | 2.16 | 2.16 | mean | 67 |
| <a id="rounds-online-p90-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 67 |
| <a id="store-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store | 1.24 MB | 1.24 MB | 1.24 MB | mean | 1 |
| <a id="store-pool-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store-pool | 469 kB | 469 kB | 469 kB | mean | 1 |
| <a id="test-rate-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>test-rate | 0.493 | 0.493 | 0.493 | mean | 142 |
| <a id="verify-bytes-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall | 1.63 s | 1.63 s | 1.63 s | median | 67 |
| <a id="wall-keygen-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-keygen | 1.45 s | 1.45 s | 1.45 s | median | 1 |
| <a id="wall-offline-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-offline | 1.58 s | 1.58 s | 1.58 s | median | 67 |
| <a id="wall-online-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online | 55.1 ms | 55.1 ms | 55.1 ms | median | 67 |
| <a id="wall-online-p90-t21-n25-f8-rounds2-width4-ahead0-length12-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online-p90 | 78.7 ms | 50.7 ms | 102 ms | p90 | 67 |

<a id="t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>

## t = 21, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, degree = 10

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>accept | 0.543 | 0.543 | 0.543 | mean | 140 |
| <a id="attempts-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts | 1.84 | 1.84 | 1.84 | mean | 76 |
| <a id="attempts-used-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>attempts-used | 1.84 | 1.84 | 1.84 | mean | 76 |
| <a id="bodies-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bodies | 3.47 | 3.47 | 3.47 | mean | 76 |
| <a id="bytes-attempt-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-attempt | 15.8 kB | 15.8 kB | 15.8 kB | mean | 140 |
| <a id="bytes-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-keygen | 899 kB | 899 kB | 899 kB | mean | 1 |
| <a id="bytes-later-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-later | 33.9 kB | 33.9 kB | 33.9 kB | mean | 76 |
| <a id="bytes-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-offline | 29.1 kB | 29.1 kB | 29.1 kB | mean | 76 |
| <a id="bytes-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>bytes-online | 4.81 kB | 4.81 kB | 4.81 kB | mean | 76 |
| <a id="coordinator-bytes-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-keygen | 20 MB | 20 MB | 20 MB | mean | 1 |
| <a id="coordinator-bytes-later-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-later | 2.25 MB | 2.25 MB | 2.25 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-offline | 2.25 MB | 2.25 MB | 2.25 MB | mean | 76 |
| <a id="coordinator-bytes-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>coordinator-bytes-online | 5.11 kB | 5.11 kB | 5.11 kB | mean | 76 |
| <a id="cpu-coordinator-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator | 22.2 ms | 22.2 ms | 22.2 ms | median | 76 |
| <a id="cpu-coordinator-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-keygen | 68.4 ms | 68.4 ms | 68.4 ms | median | 1 |
| <a id="cpu-coordinator-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-offline | 5.63 ms | 5.63 ms | 5.63 ms | median | 76 |
| <a id="cpu-coordinator-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-coordinator-online | 16.6 ms | 16.6 ms | 16.6 ms | median | 76 |
| <a id="cpu-party-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party | 1.22 s | 1.22 s | 1.22 s | median | 76 |
| <a id="cpu-party-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-keygen | 2.97 s | 2.97 s | 2.97 s | median | 1 |
| <a id="cpu-party-mean-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean | 1.15 s | 1.15 s | 1.15 s | median | 76 |
| <a id="cpu-party-mean-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-keygen | 2.26 s | 2.26 s | 2.26 s | median | 1 |
| <a id="cpu-party-mean-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-offline | 1.07 s | 1.07 s | 1.07 s | median | 76 |
| <a id="cpu-party-mean-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-mean-online | 98.2 ms | 98.2 ms | 98.2 ms | median | 76 |
| <a id="cpu-party-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-offline | 1.22 s | 1.22 s | 1.22 s | median | 76 |
| <a id="cpu-party-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>cpu-party-online | 102 ms | 102 ms | 102 ms | median | 76 |
| <a id="format-rate-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>format-rate | 0.927 | 0.927 | 0.927 | mean | 82 |
| <a id="in-bytes-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-keygen | 902 kB | 902 kB | 902 kB | mean | 1 |
| <a id="in-bytes-later-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-later | 91.3 kB | 91.3 kB | 91.3 kB | mean | 76 |
| <a id="in-bytes-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-offline | 91.1 kB | 91.1 kB | 91.1 kB | mean | 76 |
| <a id="in-bytes-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>in-bytes-online | 243 B | 243 B | 243 B | mean | 76 |
| <a id="kits-used-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>kits-used | 6.71 | 6.71 | 6.71 | mean | 76 |
| <a id="lists-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>lists | 1.08 | 1.08 | 1.08 | mean | 76 |
| <a id="rounds-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online | 3.32 | 3.32 | 3.32 | mean | 76 |
| <a id="rounds-online-p90-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 76 |
| <a id="store-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store | 1.24 MB | 1.24 MB | 1.24 MB | mean | 1 |
| <a id="store-pool-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>store-pool | 363 kB | 363 kB | 363 kB | mean | 1 |
| <a id="test-rate-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>test-rate | 0.586 | 0.586 | 0.586 | mean | 140 |
| <a id="verify-bytes-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall | 1.37 s | 1.37 s | 1.37 s | median | 76 |
| <a id="wall-keygen-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-keygen | 3.17 s | 3.17 s | 3.17 s | median | 1 |
| <a id="wall-offline-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-offline | 1.25 s | 1.25 s | 1.25 s | median | 76 |
| <a id="wall-online-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online | 124 ms | 124 ms | 124 ms | median | 76 |
| <a id="wall-online-p90-t21-n25-f8-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-degree10"></a>wall-online-p90 | 194 ms | 104 ms | 268 ms | p90 | 76 |
