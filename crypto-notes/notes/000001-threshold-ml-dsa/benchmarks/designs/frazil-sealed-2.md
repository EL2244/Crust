# Measured costs: Frazil, sealed

The form that tolerates cloned processes and repeated draws within a budget. Batches, lists and first signatures run as in the rows of Frazil, on a sealed set-up. See the [page](../../ideas/test-hidden/frazil.md), [specification](../../specs/frazil.md), [frazil](../../code/frazil).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: all holders, or the signers that each batch names; *rounds*: the least rounds after the message; *width*: positions that one step names; *ahead*: positions whose masks ride on a release; *length*: positions of a list; *slots*: gates that one message carries, with all holders as preparers; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams.

Costs of this design: *store-pool*: the most that a holder has in memory after a batch, with each vector packed.

This page has parts: [1](frazil-sealed.md), 2.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil guards=all 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil guards=named 3-of-4 5-of-7 7-of-10 9-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh frazil guards=all 17-of-17 13-of-13` | measured, 8 | `163f9d9e8d62` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh frazil guards=all 13-of-19` | measured, 8 | `163f9d9e8d62` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh frazil guards=named 13-of-19` | measured, 8 | `163f9d9e8d62` |
| <a id="run-8"></a>8 | `taskset -c 0-24 bash code/bench.sh frazil guards=all 17-of-25 rounds=2` | measured, 25 | `163f9d9e8d62` |
| <a id="run-9"></a>9 | `taskset -c 0-24 bash code/bench.sh frazil guards=all 17-of-25 rounds=3` | measured, 25 | `163f9d9e8d62` |
| <a id="run-10"></a>10 | `taskset -c 0-24 bash code/bench.sh frazil guards=named 17-of-25 rounds=2` | measured, 25 | `163f9d9e8d62` |
| <a id="run-11"></a>11 | `taskset -c 0-24 bash code/bench.sh frazil guards=named 17-of-25 rounds=3` | measured, 25 | `163f9d9e8d62` |

<a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 138 kB | 120 kB | 344 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 136 ms | 135 ms | 136 ms | median | 16 |

<a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 95 kB | 84.6 kB | 167 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 202 ms | 198 ms | 206 ms | median | 16 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 143 kB | 115 kB | 238 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds2-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 136 ms | 135 ms | 137 ms | median | 16 |

<a id="t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 84.8 kB | 84.6 kB | 87.2 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-rounds3-width3-ahead0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 195 ms | 194 ms | 198 ms | median | 16 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.534 | 0.518 | 0.55 | mean | 843 |
| <a id="attempts-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.87 | 1.82 | 1.93 | mean | 450 |
| <a id="attempts-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.87 | 1.82 | 1.93 | mean | 450 |
| <a id="bodies-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.37 | 3.34 | 3.41 | mean | 450 |
| <a id="bytes-attempt-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 23.1 kB | 23.1 kB | 23.1 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 98.9 kB | 98.9 kB | 98.9 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 48.8 kB | 47.6 kB | 50.1 kB | mean | 450 |
| <a id="bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 43.2 kB | 42.1 kB | 44.4 kB | mean | 450 |
| <a id="bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 5.64 kB | 5.58 kB | 5.7 kB | mean | 450 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.37 MB | 1.33 MB | 1.4 MB | mean | 450 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.36 MB | 1.33 MB | 1.4 MB | mean | 450 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 1.81 kB | 1.79 kB | 1.82 kB | mean | 450 |
| <a id="cpu-coordinator-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 12.1 ms | 12.1 ms | 12.2 ms | median | 450 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 4.03 ms | 4.02 ms | 4.04 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 2.92 ms | 2.91 ms | 2.94 ms | median | 450 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 9.2 ms | 9.15 ms | 9.25 ms | median | 450 |
| <a id="cpu-party-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 47.5 ms | 47 ms | 48 ms | median | 450 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 36.8 ms | 36.7 ms | 36.9 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 42.6 ms | 42.1 ms | 43 ms | median | 450 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 36.2 ms | 36.1 ms | 36.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 34.7 ms | 34.3 ms | 35.1 ms | median | 450 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 11.4 ms | 11.3 ms | 11.4 ms | median | 450 |
| <a id="cpu-party-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 36.1 ms | 35.7 ms | 36.6 ms | median | 450 |
| <a id="cpu-party-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 11.4 ms | 11.4 ms | 11.5 ms | median | 450 |
| <a id="format-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.983 | 0.973 | 0.991 | mean | 458 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 105 kB | 102 kB | 108 kB | mean | 450 |
| <a id="in-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 105 kB | 102 kB | 108 kB | mean | 450 |
| <a id="in-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 201 B | 199 B | 203 B | mean | 450 |
| <a id="kits-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 450 |
| <a id="lists-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.02 | 1.01 | 1.03 | mean | 450 |
| <a id="rounds-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.14 | 2.12 | 2.16 | mean | 450 |
| <a id="rounds-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 5 | p90 | 450 |
| <a id="store-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 284 kB | 284 kB | 284 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 410 kB | 410 kB | 410 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.543 | 0.532 | 0.555 | mean | 843 |
| <a id="verify-bytes-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 61.1 ms | 60.5 ms | 61.7 ms | median | 450 |
| <a id="wall-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 42.1 ms | 42.1 ms | 42.1 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 40.4 ms | 39.9 ms | 40.9 ms | median | 450 |
| <a id="wall-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 20.7 ms | 20.6 ms | 20.8 ms | median | 450 |
| <a id="wall-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 34.4 ms | 18.6 ms | 54.1 ms | p90 | 450 |

<a id="t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 9, n = 13, f = 4, rounds = 2, width = 3, ahead = 0, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.515 | 0.51 | 0.52 | mean | 839 |
| <a id="attempts-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.94 | 1.92 | 1.96 | mean | 432 |
| <a id="attempts-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.94 | 1.92 | 1.96 | mean | 432 |
| <a id="bodies-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.4 | 3.36 | 3.44 | mean | 432 |
| <a id="bytes-attempt-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 23.1 kB | 23.1 kB | 23.1 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 98.9 kB | 98.9 kB | 98.9 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 50.7 kB | 50.3 kB | 51 kB | mean | 432 |
| <a id="bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 45 kB | 44.6 kB | 45.4 kB | mean | 432 |
| <a id="bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 5.68 kB | 5.63 kB | 5.74 kB | mean | 432 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 1.4 MB | 1.39 MB | 1.41 MB | mean | 432 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 1.4 MB | 1.39 MB | 1.41 MB | mean | 432 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 1.81 kB | 1.8 kB | 1.82 kB | mean | 432 |
| <a id="cpu-coordinator-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 12.4 ms | 12.3 ms | 12.4 ms | median | 432 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 3.98 ms | 3.96 ms | 3.99 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 3.06 ms | 3.02 ms | 3.09 ms | median | 432 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 9.3 ms | 9.26 ms | 9.34 ms | median | 432 |
| <a id="cpu-party-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 49.2 ms | 49.1 ms | 49.4 ms | median | 432 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 36.7 ms | 36.7 ms | 36.7 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 44.5 ms | 44.3 ms | 44.7 ms | median | 432 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 36 ms | 36 ms | 36 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 36.6 ms | 36.3 ms | 36.8 ms | median | 432 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 11.4 ms | 11.4 ms | 11.5 ms | median | 432 |
| <a id="cpu-party-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 37.9 ms | 37.6 ms | 38.2 ms | median | 432 |
| <a id="cpu-party-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 11.5 ms | 11.4 ms | 11.5 ms | median | 432 |
| <a id="format-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.982 | 0.977 | 0.986 | mean | 440 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 109 kB | 108 kB | 110 kB | mean | 432 |
| <a id="in-bytes-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 109 kB | 108 kB | 110 kB | mean | 432 |
| <a id="in-bytes-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 201 B | 200 B | 202 B | mean | 432 |
| <a id="kits-used-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 432 |
| <a id="lists-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.02 | 1.02 | 1.02 | mean | 432 |
| <a id="rounds-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.16 | 2.14 | 2.17 | mean | 432 |
| <a id="rounds-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 3 | 2 | 6 | p90 | 432 |
| <a id="store-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 284 kB | 284 kB | 284 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 277 kB | 277 kB | 277 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.524 | 0.521 | 0.527 | mean | 839 |
| <a id="verify-bytes-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.5 µs | 99.4 µs | 99.6 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 63.2 ms | 63 ms | 63.4 ms | median | 432 |
| <a id="wall-keygen-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 41.3 ms | 41.3 ms | 41.4 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 42.3 ms | 42.1 ms | 42.6 ms | median | 432 |
| <a id="wall-online-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 20.9 ms | 20.8 ms | 21 ms | median | 432 |
| <a id="wall-online-p90-t9-n13-f4-rounds2-width3-ahead0-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 34.4 ms | 18.7 ms | 70 ms | p90 | 432 |

<a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.587 | 0.579 | 0.596 | mean | 841 |
| <a id="attempts-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.7 | 1.68 | 1.73 | mean | 494 |
| <a id="attempts-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.7 | 1.68 | 1.73 | mean | 494 |
| <a id="bodies-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.26 | 3.21 | 3.3 | mean | 494 |
| <a id="bytes-attempt-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 14.9 kB | 14.9 kB | 14.9 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 98.9 kB | 98.9 kB | 98.9 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 29.2 kB | 28.9 kB | 29.6 kB | mean | 494 |
| <a id="bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 25.3 kB | 24.9 kB | 25.7 kB | mean | 494 |
| <a id="bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 3.94 kB | 3.88 kB | 3.99 kB | mean | 494 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.24 MB | 1.22 MB | 1.26 MB | mean | 494 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.24 MB | 1.22 MB | 1.26 MB | mean | 494 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 2.08 kB | 2.05 kB | 2.11 kB | mean | 494 |
| <a id="cpu-coordinator-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 18.8 ms | 18.7 ms | 18.9 ms | median | 494 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 4.01 ms | 4 ms | 4.03 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 3.41 ms | 3.4 ms | 3.43 ms | median | 494 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.4 ms | 15.3 ms | 15.5 ms | median | 494 |
| <a id="cpu-party-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 54.9 ms | 54.9 ms | 55 ms | median | 494 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 36.9 ms | 36.9 ms | 37 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 47 ms | 46.9 ms | 47 ms | median | 494 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 36.1 ms | 36.1 ms | 36.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 31.9 ms | 31.7 ms | 32.1 ms | median | 494 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 21.8 ms | 21.6 ms | 21.9 ms | median | 494 |
| <a id="cpu-party-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 33.2 ms | 33 ms | 33.4 ms | median | 494 |
| <a id="cpu-party-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 21.8 ms | 21.7 ms | 22 ms | median | 494 |
| <a id="format-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.974 | 0.962 | 0.988 | mean | 507 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 95.6 kB | 94.1 kB | 97.1 kB | mean | 494 |
| <a id="in-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 95.3 kB | 93.8 kB | 96.8 kB | mean | 494 |
| <a id="in-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 231 B | 228 B | 235 B | mean | 494 |
| <a id="kits-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.33 | 6.23 | 6.42 | mean | 494 |
| <a id="lists-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.01 | 1.04 | mean | 494 |
| <a id="rounds-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.14 | 3.09 | 3.18 | mean | 494 |
| <a id="rounds-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 494 |
| <a id="store-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 284 kB | 284 kB | 284 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 395 kB | 395 kB | 395 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.603 | 0.586 | 0.62 | mean | 841 |
| <a id="verify-bytes-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 75.5 ms | 75.4 ms | 75.6 ms | median | 494 |
| <a id="wall-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 42 ms | 41.9 ms | 42.1 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 38 ms | 37.8 ms | 38.2 ms | median | 494 |
| <a id="wall-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 37.5 ms | 37.2 ms | 37.7 ms | median | 494 |
| <a id="wall-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 38.3 ms | 35.3 ms | 89.3 ms | p90 | 494 |

<a id="t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 9, n = 13, f = 4, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, guards = named

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.582 | 0.576 | 0.587 | mean | 839 |
| <a id="attempts-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.72 | 1.7 | 1.74 | mean | 488 |
| <a id="attempts-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.72 | 1.7 | 1.74 | mean | 488 |
| <a id="bodies-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.25 | 3.16 | 3.35 | mean | 488 |
| <a id="bytes-attempt-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 14.9 kB | 14.9 kB | 14.9 kB | mean | 840 |
| <a id="bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 98.9 kB | 98.9 kB | 98.9 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 29.5 kB | 29.2 kB | 29.8 kB | mean | 488 |
| <a id="bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 25.6 kB | 25.4 kB | 25.8 kB | mean | 488 |
| <a id="bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 3.93 kB | 3.82 kB | 4.04 kB | mean | 488 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 1.24 MB | 1.23 MB | 1.25 MB | mean | 488 |
| <a id="coordinator-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 1.24 MB | 1.23 MB | 1.25 MB | mean | 488 |
| <a id="coordinator-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 2.08 kB | 2.05 kB | 2.12 kB | mean | 488 |
| <a id="cpu-coordinator-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 18.6 ms | 18.5 ms | 18.7 ms | median | 488 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 3.98 ms | 3.96 ms | 4.01 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 3.34 ms | 3.32 ms | 3.36 ms | median | 488 |
| <a id="cpu-coordinator-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15.3 ms | 15.1 ms | 15.4 ms | median | 488 |
| <a id="cpu-party-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 55 ms | 54.6 ms | 55.4 ms | median | 488 |
| <a id="cpu-party-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 36.8 ms | 36.7 ms | 36.8 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 47.1 ms | 46.7 ms | 47.4 ms | median | 488 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 36 ms | 35.9 ms | 36.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 32.1 ms | 31.9 ms | 32.3 ms | median | 488 |
| <a id="cpu-party-mean-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 21.7 ms | 21.4 ms | 21.9 ms | median | 488 |
| <a id="cpu-party-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 33.3 ms | 33.2 ms | 33.5 ms | median | 488 |
| <a id="cpu-party-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 21.7 ms | 21.5 ms | 22 ms | median | 488 |
| <a id="format-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.974 | 0.96 | 0.988 | mean | 501 |
| <a id="in-bytes-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 96.7 kB | 95.9 kB | 97.5 kB | mean | 488 |
| <a id="in-bytes-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 96.5 kB | 95.7 kB | 97.3 kB | mean | 488 |
| <a id="in-bytes-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 231 B | 227 B | 235 B | mean | 488 |
| <a id="kits-used-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.33 | 6.2 | 6.46 | mean | 488 |
| <a id="lists-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.03 | 1.01 | 1.04 | mean | 488 |
| <a id="rounds-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 24 |
| <a id="rounds-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.14 | 3.08 | 3.2 | mean | 488 |
| <a id="rounds-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 488 |
| <a id="store-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 284 kB | 284 kB | 284 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 271 kB | 271 kB | 271 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.597 | 0.594 | 0.6 | mean | 839 |
| <a id="verify-bytes-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.8 µs | 99.7 µs | 99.9 µs | median | 1984 |
| <a id="wall-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 75.3 ms | 74.7 ms | 75.9 ms | median | 488 |
| <a id="wall-keygen-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 41.6 ms | 41.5 ms | 41.7 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 38.1 ms | 37.9 ms | 38.3 ms | median | 488 |
| <a id="wall-online-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 37.2 ms | 36.8 ms | 37.6 ms | median | 488 |
| <a id="wall-online-p90-t9-n13-f4-rounds3-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 37.9 ms | 35.1 ms | 83 ms | p90 | 488 |

<a id="t13-n13-f6-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 13, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n13-f6-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 307 kB | 289 kB | 579 kB | mean | 16 |
| <a id="wall-first-t13-n13-f6-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 277 ms | 275 ms | 280 ms | median | 16 |

<a id="t13-n13-f6-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 13, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n13-f6-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 239 kB | 239 kB | 239 kB | mean | 16 |
| <a id="wall-first-t13-n13-f6-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 299 ms | 290 ms | 314 ms | median | 16 |

<a id="t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 13, f = 6, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.448 | 0.423 | 0.473 | mean | 145 |
| <a id="attempts-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 2.23 | 2.11 | 2.37 | mean | 65 |
| <a id="attempts-used-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 2.23 | 2.11 | 2.37 | mean | 65 |
| <a id="bodies-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.69 | 3.6 | 3.8 | mean | 65 |
| <a id="bytes-attempt-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 73.1 kB | 73.1 kB | 73.1 kB | mean | 144 |
| <a id="bytes-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 130 kB | 130 kB | 130 kB | mean | 2 |
| <a id="bytes-later-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 169 kB | 157 kB | 182 kB | mean | 65 |
| <a id="bytes-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 162 kB | 150 kB | 175 kB | mean | 65 |
| <a id="bytes-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 6.71 kB | 6.55 kB | 6.89 kB | mean | 65 |
| <a id="coordinator-bytes-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.81 MB | 1.81 MB | 1.81 MB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.66 MB | 1.54 MB | 1.8 MB | mean | 65 |
| <a id="coordinator-bytes-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.66 MB | 1.54 MB | 1.8 MB | mean | 65 |
| <a id="coordinator-bytes-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 2.57 kB | 2.57 kB | 2.57 kB | mean | 65 |
| <a id="cpu-coordinator-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 14.6 ms | 14.1 ms | 15.1 ms | median | 65 |
| <a id="cpu-coordinator-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 4.08 ms | 4.04 ms | 4.12 ms | median | 2 |
| <a id="cpu-coordinator-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 3.65 ms | 3.32 ms | 3.98 ms | median | 65 |
| <a id="cpu-coordinator-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 11 ms | 10.8 ms | 11.1 ms | median | 65 |
| <a id="cpu-party-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 130 ms | 125 ms | 135 ms | median | 65 |
| <a id="cpu-party-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 51.8 ms | 51.7 ms | 52 ms | median | 2 |
| <a id="cpu-party-mean-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 129 ms | 125 ms | 134 ms | median | 65 |
| <a id="cpu-party-mean-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 50.4 ms | 50.4 ms | 50.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 119 ms | 115 ms | 124 ms | median | 65 |
| <a id="cpu-party-mean-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 10.2 ms | 10.1 ms | 10.4 ms | median | 65 |
| <a id="cpu-party-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 120 ms | 115 ms | 124 ms | median | 65 |
| <a id="cpu-party-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 10.3 ms | 10.1 ms | 10.4 ms | median | 65 |
| <a id="format-rate-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 1 | 1 | 1 | mean | 65 |
| <a id="in-bytes-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 140 kB | 140 kB | 140 kB | mean | 2 |
| <a id="in-bytes-later-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 128 kB | 119 kB | 139 kB | mean | 65 |
| <a id="in-bytes-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 128 kB | 119 kB | 138 kB | mean | 65 |
| <a id="in-bytes-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 198 B | 198 B | 198 B | mean | 65 |
| <a id="kits-used-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 65 |
| <a id="lists-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1 | 1 | 1 | mean | 65 |
| <a id="rounds-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.23 | 2.2 | 2.27 | mean | 65 |
| <a id="rounds-online-p90-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 2 | 4 | p90 | 65 |
| <a id="store-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 93.4 kB | 93.4 kB | 93.4 kB | mean | 2 |
| <a id="store-pool-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 272 kB | 272 kB | 272 kB | mean | 1 |
| <a id="test-rate-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.448 | 0.423 | 0.473 | mean | 145 |
| <a id="verify-bytes-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 149 ms | 144 ms | 155 ms | median | 65 |
| <a id="wall-keygen-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 56.6 ms | 56.5 ms | 56.7 ms | median | 2 |
| <a id="wall-offline-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 128 ms | 123 ms | 133 ms | median | 65 |
| <a id="wall-online-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 21.3 ms | 21 ms | 21.6 ms | median | 65 |
| <a id="wall-online-p90-t13-n13-f6-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 34.4 ms | 17 ms | 53.5 ms | p90 | 65 |

<a id="t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 13, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.574 | 0.528 | 0.623 | mean | 141 |
| <a id="attempts-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.74 | 1.6 | 1.89 | mean | 81 |
| <a id="attempts-used-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.74 | 1.6 | 1.89 | mean | 81 |
| <a id="bodies-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.22 | 3.21 | 3.24 | mean | 81 |
| <a id="bytes-attempt-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 59.9 kB | 59.8 kB | 59.9 kB | mean | 144 |
| <a id="bytes-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 130 kB | 130 kB | 130 kB | mean | 2 |
| <a id="bytes-later-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 110 kB | 104 kB | 117 kB | mean | 81 |
| <a id="bytes-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 106 kB | 100 kB | 113 kB | mean | 81 |
| <a id="bytes-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 3.84 kB | 3.82 kB | 3.85 kB | mean | 81 |
| <a id="coordinator-bytes-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 1.81 MB | 1.81 MB | 1.81 MB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.33 MB | 1.25 MB | 1.42 MB | mean | 81 |
| <a id="coordinator-bytes-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.33 MB | 1.25 MB | 1.42 MB | mean | 81 |
| <a id="coordinator-bytes-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 2.93 kB | 2.93 kB | 2.93 kB | mean | 81 |
| <a id="cpu-coordinator-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 18.1 ms | 18 ms | 18.1 ms | median | 81 |
| <a id="cpu-coordinator-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 4.34 ms | 4.28 ms | 4.39 ms | median | 2 |
| <a id="cpu-coordinator-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 3.03 ms | 2.99 ms | 3.08 ms | median | 81 |
| <a id="cpu-coordinator-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15 ms | 15 ms | 15.1 ms | median | 81 |
| <a id="cpu-party-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 111 ms | 109 ms | 114 ms | median | 81 |
| <a id="cpu-party-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 52.3 ms | 51.8 ms | 52.8 ms | median | 2 |
| <a id="cpu-party-mean-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 110 ms | 107 ms | 113 ms | median | 81 |
| <a id="cpu-party-mean-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 51.2 ms | 50.8 ms | 51.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 92.6 ms | 90 ms | 95.3 ms | median | 81 |
| <a id="cpu-party-mean-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 17.5 ms | 17.5 ms | 17.5 ms | median | 81 |
| <a id="cpu-party-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 93.7 ms | 91 ms | 96.3 ms | median | 81 |
| <a id="cpu-party-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 17.8 ms | 17.8 ms | 17.8 ms | median | 81 |
| <a id="format-rate-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 1 | 1 | 1 | mean | 81 |
| <a id="in-bytes-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 140 kB | 140 kB | 140 kB | mean | 2 |
| <a id="in-bytes-later-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 102 kB | 96.5 kB | 109 kB | mean | 81 |
| <a id="in-bytes-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 102 kB | 96.3 kB | 109 kB | mean | 81 |
| <a id="in-bytes-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 226 B | 225 B | 226 B | mean | 81 |
| <a id="kits-used-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.22 | 6.21 | 6.24 | mean | 81 |
| <a id="lists-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1 | 1 | 1 | mean | 81 |
| <a id="rounds-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 2 |
| <a id="rounds-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 4 |
| <a id="rounds-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.07 | 3.07 | 3.08 | mean | 81 |
| <a id="rounds-online-p90-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 4 | p90 | 81 |
| <a id="store-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 93.4 kB | 93.4 kB | 93.4 kB | mean | 2 |
| <a id="store-pool-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 224 kB | 224 kB | 224 kB | mean | 1 |
| <a id="test-rate-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.574 | 0.528 | 0.623 | mean | 141 |
| <a id="verify-bytes-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 132 ms | 130 ms | 135 ms | median | 81 |
| <a id="wall-keygen-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 57.7 ms | 57.2 ms | 58.3 ms | median | 2 |
| <a id="wall-offline-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 99.4 ms | 96.5 ms | 102 ms | median | 81 |
| <a id="wall-online-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 33 ms | 33 ms | 33.1 ms | median | 81 |
| <a id="wall-online-p90-t13-n13-f6-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 32.2 ms | 31.7 ms | 48.7 ms | p90 | 81 |

<a id="t17-n17-f8-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 17, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f8-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 338 kB | 300 kB | 600 kB | mean | 8 |
| <a id="wall-first-t17-n17-f8-rounds2-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 1.51 s | 1.51 s | 1.52 s | median | 8 |

<a id="t17-n17-f8-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 17, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f8-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 274 kB | 243 kB | 486 kB | mean | 8 |
| <a id="wall-first-t17-n17-f8-rounds3-width3-ahead0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 1.42 s | 1.41 s | 1.42 s | median | 8 |

<a id="t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 17, f = 8, rounds = 2, width = 3, ahead = 0, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.493 | 0.493 | 0.493 | mean | 71 |
| <a id="attempts-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 2.03 | 2.03 | 2.03 | mean | 35 |
| <a id="attempts-used-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 2.03 | 2.03 | 2.03 | mean | 35 |
| <a id="bodies-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.51 | 3.51 | 3.51 | mean | 35 |
| <a id="bytes-attempt-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 75.5 kB | 75.5 kB | 75.5 kB | mean | 72 |
| <a id="bytes-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 436 kB | 436 kB | 436 kB | mean | 1 |
| <a id="bytes-later-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 163 kB | 163 kB | 163 kB | mean | 35 |
| <a id="bytes-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 155 kB | 155 kB | 155 kB | mean | 35 |
| <a id="bytes-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 7.32 kB | 7.32 kB | 7.32 kB | mean | 35 |
| <a id="coordinator-bytes-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 7.58 MB | 7.58 MB | 7.58 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 2.02 MB | 2.02 MB | 2.02 MB | mean | 35 |
| <a id="coordinator-bytes-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 2.02 MB | 2.02 MB | 2.02 MB | mean | 35 |
| <a id="coordinator-bytes-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 3.54 kB | 3.54 kB | 3.54 kB | mean | 35 |
| <a id="cpu-coordinator-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 15.9 ms | 15.9 ms | 15.9 ms | median | 35 |
| <a id="cpu-coordinator-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 11.6 ms | 11.6 ms | 11.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 4.4 ms | 4.4 ms | 4.4 ms | median | 35 |
| <a id="cpu-coordinator-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 11.5 ms | 11.5 ms | 11.5 ms | median | 35 |
| <a id="cpu-party-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 722 ms | 722 ms | 722 ms | median | 35 |
| <a id="cpu-party-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 445 ms | 445 ms | 445 ms | median | 1 |
| <a id="cpu-party-mean-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 714 ms | 714 ms | 714 ms | median | 35 |
| <a id="cpu-party-mean-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 418 ms | 418 ms | 418 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 692 ms | 692 ms | 692 ms | median | 35 |
| <a id="cpu-party-mean-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 21.9 ms | 21.9 ms | 21.9 ms | median | 35 |
| <a id="cpu-party-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 700 ms | 700 ms | 700 ms | median | 35 |
| <a id="cpu-party-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 22.8 ms | 22.8 ms | 22.8 ms | median | 35 |
| <a id="format-rate-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.946 | 0.946 | 0.946 | mean | 37 |
| <a id="in-bytes-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 446 kB | 446 kB | 446 kB | mean | 1 |
| <a id="in-bytes-later-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 119 kB | 119 kB | 119 kB | mean | 35 |
| <a id="in-bytes-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 119 kB | 119 kB | 119 kB | mean | 35 |
| <a id="in-bytes-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 208 B | 208 B | 208 B | mean | 35 |
| <a id="kits-used-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 35 |
| <a id="lists-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.06 | 1.06 | 1.06 | mean | 35 |
| <a id="rounds-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.23 | 2.23 | 2.23 | mean | 35 |
| <a id="store-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 514 kB | 514 kB | 514 kB | mean | 1 |
| <a id="store-pool-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 278 kB | 278 kB | 278 kB | mean | 1 |
| <a id="test-rate-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.521 | 0.521 | 0.521 | mean | 71 |
| <a id="verify-bytes-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 747 ms | 747 ms | 747 ms | median | 35 |
| <a id="wall-keygen-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 475 ms | 475 ms | 475 ms | median | 1 |
| <a id="wall-offline-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 712 ms | 712 ms | 712 ms | median | 35 |
| <a id="wall-online-t17-n17-f8-rounds2-width3-ahead0-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 34.9 ms | 34.9 ms | 34.9 ms | median | 35 |

<a id="t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 17, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, guards = all

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.586 | 0.586 | 0.586 | mean | 70 |
| <a id="attempts-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 41 |
| <a id="attempts-used-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.71 | 1.71 | 1.71 | mean | 41 |
| <a id="bodies-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.44 | 3.44 | 3.44 | mean | 41 |
| <a id="bytes-attempt-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 60.2 kB | 60.2 kB | 60.2 kB | mean | 72 |
| <a id="bytes-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 436 kB | 436 kB | 436 kB | mean | 1 |
| <a id="bytes-later-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 110 kB | 110 kB | 110 kB | mean | 41 |
| <a id="bytes-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 106 kB | 106 kB | 106 kB | mean | 41 |
| <a id="bytes-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 4.36 kB | 4.36 kB | 4.36 kB | mean | 41 |
| <a id="coordinator-bytes-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 7.58 MB | 7.58 MB | 7.58 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.72 MB | 1.72 MB | 1.72 MB | mean | 41 |
| <a id="coordinator-bytes-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.72 MB | 1.72 MB | 1.72 MB | mean | 41 |
| <a id="coordinator-bytes-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 4.13 kB | 4.13 kB | 4.13 kB | mean | 41 |
| <a id="cpu-coordinator-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 20.8 ms | 20.8 ms | 20.8 ms | median | 41 |
| <a id="cpu-coordinator-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 10.4 ms | 10.4 ms | 10.4 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 4.49 ms | 4.49 ms | 4.49 ms | median | 41 |
| <a id="cpu-coordinator-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 16.3 ms | 16.3 ms | 16.3 ms | median | 41 |
| <a id="cpu-party-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 601 ms | 601 ms | 601 ms | median | 41 |
| <a id="cpu-party-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 424 ms | 424 ms | 424 ms | median | 1 |
| <a id="cpu-party-mean-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 595 ms | 595 ms | 595 ms | median | 41 |
| <a id="cpu-party-mean-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 416 ms | 416 ms | 416 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 541 ms | 541 ms | 541 ms | median | 41 |
| <a id="cpu-party-mean-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 53.4 ms | 53.4 ms | 53.4 ms | median | 41 |
| <a id="cpu-party-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 547 ms | 547 ms | 547 ms | median | 41 |
| <a id="cpu-party-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 53.7 ms | 53.7 ms | 53.7 ms | median | 41 |
| <a id="format-rate-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.932 | 0.932 | 0.932 | mean | 44 |
| <a id="in-bytes-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 446 kB | 446 kB | 446 kB | mean | 1 |
| <a id="in-bytes-later-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 41 |
| <a id="in-bytes-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 101 kB | 101 kB | 101 kB | mean | 41 |
| <a id="in-bytes-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 243 B | 243 B | 243 B | mean | 41 |
| <a id="kits-used-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.66 | 6.66 | 6.66 | mean | 41 |
| <a id="lists-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.07 | 1.07 | 1.07 | mean | 41 |
| <a id="rounds-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 28 | 28 | 28 | mean | 1 |
| <a id="rounds-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.29 | 3.29 | 3.29 | mean | 41 |
| <a id="store-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 514 kB | 514 kB | 514 kB | mean | 1 |
| <a id="store-pool-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 228 kB | 228 kB | 228 kB | mean | 1 |
| <a id="test-rate-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.629 | 0.629 | 0.629 | mean | 70 |
| <a id="verify-bytes-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 100 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 631 ms | 631 ms | 631 ms | median | 41 |
| <a id="wall-keygen-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 436 ms | 436 ms | 436 ms | median | 1 |
| <a id="wall-offline-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 560 ms | 560 ms | 560 ms | median | 41 |
| <a id="wall-online-t17-n17-f8-rounds3-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 71.3 ms | 71.3 ms | 71.3 ms | median | 41 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = all

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 127 kB | 123 kB | 128 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 1.84 s | 1.83 s | 1.84 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = all

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 103 kB | 91.5 kB | 183 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 1.79 s | 1.78 s | 1.81 s | median | 8 |

<a id="t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = named

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 170 kB | 119 kB | 246 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds2-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 1.86 s | 1.85 s | 3.68 s | median | 8 |

<a id="t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run, guards = named

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 103 kB | 91.5 kB | 186 kB | mean | 8 |
| <a id="wall-first-t13-n19-f6-rounds3-width3-ahead0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 1.79 s | 1.78 s | 1.8 s | median | 8 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = all

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.537 | 0.537 | 0.537 | mean | 136 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.86 | 1.86 | 1.86 | mean | 73 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.86 | 1.86 | 1.86 | mean | 73 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 4.38 | 4.38 | 4.38 | mean | 73 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 633 kB | 633 kB | 633 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 44.6 kB | 44.6 kB | 44.6 kB | mean | 73 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 36.7 kB | 36.7 kB | 36.7 kB | mean | 73 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 7.88 kB | 7.88 kB | 7.88 kB | mean | 73 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 2.13 MB | 2.13 MB | 2.13 MB | mean | 73 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 2.13 MB | 2.13 MB | 2.13 MB | mean | 73 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 2.75 kB | 2.75 kB | 2.75 kB | mean | 73 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 17 ms | 17 ms | 17 ms | median | 73 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 13.9 ms | 13.9 ms | 13.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 4.6 ms | 4.6 ms | 4.6 ms | median | 73 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 12.4 ms | 12.4 ms | 12.4 ms | median | 73 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 762 ms | 762 ms | 762 ms | median | 73 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 797 ms | 797 ms | 797 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 740 ms | 740 ms | 740 ms | median | 73 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 780 ms | 780 ms | 780 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 720 ms | 720 ms | 720 ms | median | 73 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 30.2 ms | 30.2 ms | 30.2 ms | median | 73 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 731 ms | 731 ms | 731 ms | median | 73 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 30.6 ms | 30.6 ms | 30.6 ms | median | 73 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.973 | 0.973 | 0.973 | mean | 75 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 112 kB | 112 kB | 112 kB | mean | 73 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 112 kB | 112 kB | 112 kB | mean | 73 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 211 B | 211 B | 211 B | mean | 73 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 73 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.03 | 1.03 | 1.03 | mean | 73 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.12 | 2.12 | 2.12 | mean | 73 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 73 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 422 kB | 422 kB | 422 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.551 | 0.551 | 0.551 | mean | 136 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.9 µs | 99.7 µs | 99.9 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 784 ms | 784 ms | 784 ms | median | 73 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 816 ms | 816 ms | 816 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 741 ms | 741 ms | 741 ms | median | 73 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 43.7 ms | 43.7 ms | 43.7 ms | median | 73 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 47.4 ms | 40.8 ms | 80.7 ms | p90 | 73 |

<a id="t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 13, n = 19, f = 6, rounds = 2, width = 4, ahead = 0, length = 12, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = named

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.54 | 0.54 | 0.54 | mean | 139 |
| <a id="attempts-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.85 | 1.85 | 1.85 | mean | 75 |
| <a id="attempts-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.85 | 1.85 | 1.85 | mean | 75 |
| <a id="bodies-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 4.37 | 4.37 | 4.37 | mean | 75 |
| <a id="bytes-attempt-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 633 kB | 633 kB | 633 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 43.6 kB | 43.6 kB | 43.6 kB | mean | 75 |
| <a id="bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 35.7 kB | 35.7 kB | 35.7 kB | mean | 75 |
| <a id="bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 7.87 kB | 7.87 kB | 7.87 kB | mean | 75 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 2.04 MB | 2.04 MB | 2.04 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 2.04 MB | 2.04 MB | 2.04 MB | mean | 75 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 2.79 kB | 2.79 kB | 2.79 kB | mean | 75 |
| <a id="cpu-coordinator-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 16.7 ms | 16.7 ms | 16.7 ms | median | 75 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 14 ms | 14 ms | 14 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 4.27 ms | 4.27 ms | 4.27 ms | median | 75 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 12.4 ms | 12.4 ms | 12.4 ms | median | 75 |
| <a id="cpu-party-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 742 ms | 742 ms | 742 ms | median | 75 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 812 ms | 812 ms | 812 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 723 ms | 723 ms | 723 ms | median | 75 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 790 ms | 790 ms | 790 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 702 ms | 702 ms | 702 ms | median | 75 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 30.5 ms | 30.5 ms | 30.5 ms | median | 75 |
| <a id="cpu-party-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 714 ms | 714 ms | 714 ms | median | 75 |
| <a id="cpu-party-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 30.8 ms | 30.8 ms | 30.8 ms | median | 75 |
| <a id="format-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.962 | 0.962 | 0.962 | mean | 78 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 109 kB | 109 kB | 109 kB | mean | 75 |
| <a id="in-bytes-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 109 kB | 109 kB | 109 kB | mean | 75 |
| <a id="in-bytes-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 214 B | 214 B | 214 B | mean | 75 |
| <a id="kits-used-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 75 |
| <a id="lists-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.04 | 1.04 | 1.04 | mean | 75 |
| <a id="rounds-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.13 | 2.13 | 2.13 | mean | 75 |
| <a id="rounds-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 2 | 2 | 4 | p90 | 75 |
| <a id="store-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 304 kB | 304 kB | 304 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.561 | 0.561 | 0.561 | mean | 139 |
| <a id="verify-bytes-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.1 µs | 99 µs | 99.2 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 768 ms | 768 ms | 768 ms | median | 75 |
| <a id="wall-keygen-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 832 ms | 832 ms | 832 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 724 ms | 724 ms | 724 ms | median | 75 |
| <a id="wall-online-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 43.8 ms | 43.8 ms | 43.8 ms | median | 75 |
| <a id="wall-online-p90-t13-n19-f6-rounds2-width4-ahead0-length12-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 46.3 ms | 40.7 ms | 82.9 ms | p90 | 75 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = all

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.58 | 0.58 | 0.58 | mean | 138 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.73 | 1.73 | 1.73 | mean | 80 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.73 | 1.73 | 1.73 | mean | 80 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.26 | 3.26 | 3.26 | mean | 80 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 12.3 kB | 12.3 kB | 12.3 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 633 kB | 633 kB | 633 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 25.4 kB | 25.4 kB | 25.4 kB | mean | 80 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 21.5 kB | 21.5 kB | 21.5 kB | mean | 80 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 3.9 kB | 3.9 kB | 3.9 kB | mean | 80 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 1.87 MB | 1.87 MB | 1.87 MB | mean | 80 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 1.87 MB | 1.87 MB | 1.87 MB | mean | 80 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 3.04 kB | 3.04 kB | 3.04 kB | mean | 80 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 20.4 ms | 20.4 ms | 20.4 ms | median | 80 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 16.4 ms | 16.4 ms | 16.4 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 4.83 ms | 4.83 ms | 4.83 ms | median | 80 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 80 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 581 ms | 581 ms | 581 ms | median | 80 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 816 ms | 816 ms | 816 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 551 ms | 551 ms | 551 ms | median | 80 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 793 ms | 793 ms | 793 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 505 ms | 505 ms | 505 ms | median | 80 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 66.5 ms | 66.5 ms | 66.5 ms | median | 80 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 514 ms | 514 ms | 514 ms | median | 80 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 66.8 ms | 66.8 ms | 66.8 ms | median | 80 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.964 | 0.964 | 0.964 | mean | 83 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 98.4 kB | 98.4 kB | 98.4 kB | mean | 80 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 98.2 kB | 98.2 kB | 98.2 kB | mean | 80 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 234 B | 234 B | 234 B | mean | 80 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.38 | 6.38 | 6.38 | mean | 80 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.04 | 1.04 | 1.04 | mean | 80 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.16 | 3.16 | 3.16 | mean | 80 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 80 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 989 kB | 989 kB | 989 kB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 375 kB | 375 kB | 375 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.601 | 0.601 | 0.601 | mean | 138 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.9 µs | 99.8 µs | 100 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 609 ms | 609 ms | 609 ms | median | 80 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 835 ms | 835 ms | 835 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 525 ms | 525 ms | 525 ms | median | 80 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 83.9 ms | 83.9 ms | 83.9 ms | median | 80 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online-p90 | 88.9 ms | 78.3 ms | 166 ms | p90 | 80 |

<a id="t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 13, n = 19, f = 6, rounds = 3, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, guards = named

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.547 | 0.547 | 0.547 | mean | 139 |
| <a id="attempts-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.83 | 1.83 | 1.83 | mean | 76 |
| <a id="attempts-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.83 | 1.83 | 1.83 | mean | 76 |
| <a id="bodies-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.43 | 3.43 | 3.43 | mean | 76 |
| <a id="bytes-attempt-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 12.3 kB | 12.3 kB | 12.3 kB | mean | 140 |
| <a id="bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 633 kB | 633 kB | 633 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 26.7 kB | 26.7 kB | 26.7 kB | mean | 76 |
| <a id="bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 22.7 kB | 22.7 kB | 22.7 kB | mean | 76 |
| <a id="bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 4.07 kB | 4.07 kB | 4.07 kB | mean | 76 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 1.94 MB | 1.94 MB | 1.94 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 1.93 MB | 1.93 MB | 1.93 MB | mean | 76 |
| <a id="coordinator-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 3.02 kB | 3.02 kB | 3.02 kB | mean | 76 |
| <a id="cpu-coordinator-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 21 ms | 21 ms | 21 ms | median | 76 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 16.7 ms | 16.7 ms | 16.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 5.14 ms | 5.14 ms | 5.14 ms | median | 76 |
| <a id="cpu-coordinator-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15.9 ms | 15.9 ms | 15.9 ms | median | 76 |
| <a id="cpu-party-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 612 ms | 612 ms | 612 ms | median | 76 |
| <a id="cpu-party-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 825 ms | 825 ms | 825 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 581 ms | 581 ms | 581 ms | median | 76 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 796 ms | 796 ms | 796 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 533 ms | 533 ms | 533 ms | median | 76 |
| <a id="cpu-party-mean-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 68.8 ms | 68.8 ms | 68.8 ms | median | 76 |
| <a id="cpu-party-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 543 ms | 543 ms | 543 ms | median | 76 |
| <a id="cpu-party-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 69.4 ms | 69.4 ms | 69.4 ms | median | 76 |
| <a id="format-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.987 | 0.987 | 0.987 | mean | 77 |
| <a id="in-bytes-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 104 kB | 104 kB | 104 kB | mean | 76 |
| <a id="in-bytes-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 103 kB | 103 kB | 103 kB | mean | 76 |
| <a id="in-bytes-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 232 B | 232 B | 232 B | mean | 76 |
| <a id="kits-used-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.47 | 6.47 | 6.47 | mean | 76 |
| <a id="lists-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.03 | 1.03 | 1.03 | mean | 76 |
| <a id="rounds-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 4 |
| <a id="rounds-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.2 | 3.2 | 3.2 | mean | 76 |
| <a id="rounds-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online-p90 | 4 | 3 | 8 | p90 | 76 |
| <a id="store-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 989 kB | 989 kB | 989 kB | mean | 1 |
| <a id="store-pool-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 228 kB | 228 kB | 228 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.554 | 0.554 | 0.554 | mean | 139 |
| <a id="verify-bytes-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 99.5 µs | 99.4 µs | 99.8 µs | median | 1984 |
| <a id="wall-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 652 ms | 652 ms | 652 ms | median | 76 |
| <a id="wall-keygen-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 846 ms | 846 ms | 846 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 565 ms | 565 ms | 565 ms | median | 76 |
| <a id="wall-online-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 87.3 ms | 87.3 ms | 87.3 ms | median | 76 |
| <a id="wall-online-p90-t13-n19-f6-rounds3-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online-p90 | 123 ms | 78.7 ms | 243 ms | p90 | 76 |

<a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = all

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 143 kB | 143 kB | 143 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 75.9 s | 75.9 s | 75.9 s | median | 1 |

<a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = all

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>bytes-first | 197 kB | 197 kB | 197 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-all"></a>wall-first | 145 s | 145 s | 145 s | median | 1 |

<a id="t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = named

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 138 kB | 138 kB | 138 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds2-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 76 s | 76 s | 76 s | median | 1 |

<a id="t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 0, length = 3, batch = 3, slots = 9, circuits = short, streams = aes, keygen = run, guards = named

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>bytes-first | 98.7 kB | 98.7 kB | 98.7 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-rounds3-width3-ahead0-length3-batch3-slots9-circuits-short-streams-aes-keygen-run-guards-named"></a>wall-first | 73.2 s | 73.2 s | 73.2 s | median | 1 |

<a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = all

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.432 | 0.432 | 0.432 | mean | 37 |
| <a id="attempts-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 2.31 | 2.31 | 2.31 | mean | 16 |
| <a id="attempts-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 2.31 | 2.31 | 2.31 | mean | 16 |
| <a id="bodies-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 4.5 | 4.5 | 4.5 | mean | 16 |
| <a id="bytes-attempt-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 52.1 kB | 52.1 kB | 52.1 kB | mean | 16 |
| <a id="bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 42.9 kB | 42.9 kB | 42.9 kB | mean | 16 |
| <a id="bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 9.16 kB | 9.16 kB | 9.16 kB | mean | 16 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 3.29 MB | 3.29 MB | 3.29 MB | mean | 16 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 3.28 MB | 3.28 MB | 3.28 MB | mean | 16 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 3.51 kB | 3.51 kB | 3.51 kB | mean | 16 |
| <a id="cpu-coordinator-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 22.1 ms | 22.1 ms | 22.1 ms | median | 16 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 626 ms | 626 ms | 626 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 7.8 ms | 7.8 ms | 7.8 ms | median | 16 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 14.3 ms | 14.3 ms | 14.3 ms | median | 16 |
| <a id="cpu-party-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 34.1 s | 34.1 s | 34.1 s | median | 16 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 37 s | 37 s | 37 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 33.6 s | 33.6 s | 33.6 s | median | 16 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 36.3 s | 36.3 s | 36.3 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 33.1 s | 33.1 s | 33.1 s | median | 16 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 715 ms | 715 ms | 715 ms | median | 16 |
| <a id="cpu-party-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 33.5 s | 33.5 s | 33.5 s | median | 16 |
| <a id="cpu-party-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 732 ms | 732 ms | 732 ms | median | 16 |
| <a id="format-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 1 | 1 | 1 | mean | 16 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 132 kB | 132 kB | 132 kB | mean | 16 |
| <a id="in-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 131 kB | 131 kB | 131 kB | mean | 16 |
| <a id="in-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 206 B | 206 B | 206 B | mean | 16 |
| <a id="kits-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 0 | 0 | 0 | mean | 16 |
| <a id="lists-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1 | 1 | 1 | mean | 16 |
| <a id="rounds-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 2.12 | 2.12 | 2.12 | mean | 16 |
| <a id="store-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 461 kB | 461 kB | 461 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.432 | 0.432 | 0.432 | mean | 37 |
| <a id="verify-bytes-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 99.5 µs | 99.4 µs | 99.7 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 34.3 s | 34.3 s | 34.3 s | median | 16 |
| <a id="wall-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 37.8 s | 37.8 s | 37.8 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 33.5 s | 33.5 s | 33.5 s | median | 16 |
| <a id="wall-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 758 ms | 758 ms | 758 ms | median | 16 |

<a id="t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 17, n = 25, f = 8, rounds = 2, width = 4, ahead = 0, length = 12, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = named

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.568 | 0.568 | 0.568 | mean | 37 |
| <a id="attempts-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.76 | 1.76 | 1.76 | mean | 21 |
| <a id="attempts-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.76 | 1.76 | 1.76 | mean | 21 |
| <a id="bodies-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 4.19 | 4.19 | 4.19 | mean | 21 |
| <a id="bytes-attempt-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 41.3 kB | 41.3 kB | 41.3 kB | mean | 21 |
| <a id="bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 32.7 kB | 32.7 kB | 32.7 kB | mean | 21 |
| <a id="bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 8.6 kB | 8.6 kB | 8.6 kB | mean | 21 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 2.47 MB | 2.47 MB | 2.47 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 2.46 MB | 2.46 MB | 2.46 MB | mean | 21 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 3.66 kB | 3.66 kB | 3.66 kB | mean | 21 |
| <a id="cpu-coordinator-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 18.5 ms | 18.5 ms | 18.5 ms | median | 21 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 621 ms | 621 ms | 621 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 5.8 ms | 5.8 ms | 5.8 ms | median | 21 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 12.7 ms | 12.7 ms | 12.7 ms | median | 21 |
| <a id="cpu-party-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 26.1 s | 26.1 s | 26.1 s | median | 21 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 36.8 s | 36.8 s | 36.8 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 25.6 s | 25.6 s | 25.6 s | median | 21 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 36.1 s | 36.1 s | 36.1 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 25.1 s | 25.1 s | 25.1 s | median | 21 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 743 ms | 743 ms | 743 ms | median | 21 |
| <a id="cpu-party-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 25.3 s | 25.3 s | 25.3 s | median | 21 |
| <a id="cpu-party-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 754 ms | 754 ms | 754 ms | median | 21 |
| <a id="format-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 0.955 | 0.955 | 0.955 | mean | 22 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 100 kB | 100 kB | 100 kB | mean | 21 |
| <a id="in-bytes-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 100 kB | 100 kB | 100 kB | mean | 21 |
| <a id="in-bytes-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 215 B | 215 B | 215 B | mean | 21 |
| <a id="kits-used-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 0 | 0 | 0 | mean | 21 |
| <a id="lists-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1.05 | 1.05 | 1.05 | mean | 21 |
| <a id="rounds-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 2.1 | 2.1 | 2.1 | mean | 21 |
| <a id="store-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 304 kB | 304 kB | 304 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.595 | 0.595 | 0.595 | mean | 37 |
| <a id="verify-bytes-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 26.1 s | 26.1 s | 26.1 s | median | 21 |
| <a id="wall-keygen-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 37.6 s | 37.6 s | 37.6 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 25.4 s | 25.4 s | 25.4 s | median | 21 |
| <a id="wall-online-t17-n25-f8-rounds2-width4-ahead0-length12-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 783 ms | 783 ms | 783 ms | median | 21 |

<a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = all

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>accept | 0.583 | 0.583 | 0.583 | mean | 36 |
| <a id="attempts-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 21 |
| <a id="attempts-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>attempts-used | 1.71 | 1.71 | 1.71 | mean | 21 |
| <a id="bodies-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bodies | 3.29 | 3.29 | 3.29 | mean | 21 |
| <a id="bytes-attempt-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-attempt | 11 kB | 11 kB | 11 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-later | 23.1 kB | 23.1 kB | 23.1 kB | mean | 21 |
| <a id="bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-offline | 18.9 kB | 18.9 kB | 18.9 kB | mean | 21 |
| <a id="bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>bytes-online | 4.18 kB | 4.18 kB | 4.18 kB | mean | 21 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-later | 2.41 MB | 2.41 MB | 2.41 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-offline | 2.4 MB | 2.4 MB | 2.4 MB | mean | 21 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>coordinator-bytes-online | 4.02 kB | 4.02 kB | 4.02 kB | mean | 21 |
| <a id="cpu-coordinator-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator | 22.1 ms | 22.1 ms | 22.1 ms | median | 21 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-keygen | 632 ms | 632 ms | 632 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-offline | 6.47 ms | 6.47 ms | 6.47 ms | median | 21 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-coordinator-online | 15.7 ms | 15.7 ms | 15.7 ms | median | 21 |
| <a id="cpu-party-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party | 21.1 s | 21.1 s | 21.1 s | median | 21 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-keygen | 36.9 s | 36.9 s | 36.9 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean | 20.2 s | 20.2 s | 20.2 s | median | 21 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-keygen | 36.1 s | 36.1 s | 36.1 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-offline | 18.8 s | 18.8 s | 18.8 s | median | 21 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-mean-online | 2.1 s | 2.1 s | 2.1 s | median | 21 |
| <a id="cpu-party-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-offline | 19 s | 19 s | 19 s | median | 21 |
| <a id="cpu-party-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>cpu-party-online | 2.13 s | 2.13 s | 2.13 s | median | 21 |
| <a id="format-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>format-rate | 0.955 | 0.955 | 0.955 | mean | 22 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-later | 96.3 kB | 96.3 kB | 96.3 kB | mean | 21 |
| <a id="in-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-offline | 96.1 kB | 96.1 kB | 96.1 kB | mean | 21 |
| <a id="in-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>in-bytes-online | 236 B | 236 B | 236 B | mean | 21 |
| <a id="kits-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>kits-used | 6.43 | 6.43 | 6.43 | mean | 21 |
| <a id="lists-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>lists | 1.05 | 1.05 | 1.05 | mean | 21 |
| <a id="rounds-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>rounds-online | 3.19 | 3.19 | 3.19 | mean | 21 |
| <a id="store-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>store-pool | 378 kB | 378 kB | 378 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>test-rate | 0.611 | 0.611 | 0.611 | mean | 36 |
| <a id="verify-bytes-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall | 21.2 s | 21.2 s | 21.2 s | median | 21 |
| <a id="wall-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-keygen | 37.6 s | 37.6 s | 37.6 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-offline | 19 s | 19 s | 19 s | median | 21 |
| <a id="wall-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-all"></a>wall-online | 2.17 s | 2.17 s | 2.17 s | median | 21 |

<a id="t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>

## t = 17, n = 25, f = 8, rounds = 3, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, guards = named

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>accept | 0.677 | 0.677 | 0.677 | mean | 31 |
| <a id="attempts-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts | 1.48 | 1.48 | 1.48 | mean | 21 |
| <a id="attempts-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>attempts-used | 1.48 | 1.48 | 1.48 | mean | 21 |
| <a id="bodies-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bodies | 3.14 | 3.14 | 3.14 | mean | 21 |
| <a id="bytes-attempt-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-attempt | 11 kB | 11 kB | 11 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-later | 22.9 kB | 22.9 kB | 22.9 kB | mean | 21 |
| <a id="bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-offline | 18.9 kB | 18.9 kB | 18.9 kB | mean | 21 |
| <a id="bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>bytes-online | 4 kB | 4 kB | 4 kB | mean | 21 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-later | 2.37 MB | 2.37 MB | 2.37 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-offline | 2.36 MB | 2.36 MB | 2.36 MB | mean | 21 |
| <a id="coordinator-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>coordinator-bytes-online | 3.82 kB | 3.82 kB | 3.82 kB | mean | 21 |
| <a id="cpu-coordinator-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator | 21.7 ms | 21.7 ms | 21.7 ms | median | 21 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-keygen | 636 ms | 636 ms | 636 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-offline | 6.64 ms | 6.64 ms | 6.64 ms | median | 21 |
| <a id="cpu-coordinator-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-coordinator-online | 15 ms | 15 ms | 15 ms | median | 21 |
| <a id="cpu-party-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party | 21.1 s | 21.1 s | 21.1 s | median | 21 |
| <a id="cpu-party-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-keygen | 37.9 s | 37.9 s | 37.9 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean | 20.2 s | 20.2 s | 20.2 s | median | 21 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-keygen | 36.9 s | 36.9 s | 36.9 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-offline | 18.9 s | 18.9 s | 18.9 s | median | 21 |
| <a id="cpu-party-mean-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-mean-online | 2.02 s | 2.02 s | 2.02 s | median | 21 |
| <a id="cpu-party-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-offline | 19.1 s | 19.1 s | 19.1 s | median | 21 |
| <a id="cpu-party-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>cpu-party-online | 2.05 s | 2.05 s | 2.05 s | median | 21 |
| <a id="format-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>format-rate | 1 | 1 | 1 | mean | 21 |
| <a id="in-bytes-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-later | 96.3 kB | 96.3 kB | 96.3 kB | mean | 21 |
| <a id="in-bytes-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-offline | 96.1 kB | 96.1 kB | 96.1 kB | mean | 21 |
| <a id="in-bytes-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>in-bytes-online | 224 B | 224 B | 224 B | mean | 21 |
| <a id="kits-used-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>kits-used | 6.14 | 6.14 | 6.14 | mean | 21 |
| <a id="lists-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>lists | 1 | 1 | 1 | mean | 21 |
| <a id="rounds-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>rounds-online | 3.05 | 3.05 | 3.05 | mean | 21 |
| <a id="store-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>store-pool | 239 kB | 239 kB | 239 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>test-rate | 0.677 | 0.677 | 0.677 | mean | 31 |
| <a id="verify-bytes-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall | 21.2 s | 21.2 s | 21.2 s | median | 21 |
| <a id="wall-keygen-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-keygen | 38.7 s | 38.7 s | 38.7 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-offline | 19.2 s | 19.2 s | 19.2 s | median | 21 |
| <a id="wall-online-t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run-guards-named"></a>wall-online | 2.08 s | 2.08 s | 2.08 s | median | 21 |
