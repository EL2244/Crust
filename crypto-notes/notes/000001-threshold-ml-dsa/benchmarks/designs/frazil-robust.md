# Measured costs: Robust Frazil

Any 2f + 1 of 3f + 1 can continue. Rows count the steady state over whole batches. The row cpu-party-mean-online is a mean over the signers, and cpu-party-mean a mean over all preparers, whether they sign or not. See the [page](../../ideas/test-hidden/frazil-robust.md), [specification](../../specs/frazil-robust.md), [frazil-robust](../../code/frazil-robust).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *out*: holders that are left out; *audited*: attempts of a batch that are opened; *width*: positions that one step names; *ahead*: positions whose masks ride on a release; *length*: positions of a list; *slots*: gates that one message carries; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams.

Costs of this design: *bytes-dispute*: bytes sent in a dispute after one lie in a list; *in-bytes-dispute*: bytes received in it; *rounds-dispute*: its rounds; *cpu-party-dispute*: its work; *bytes-dead-batch*: bytes sent in the search of one dead batch; *in-bytes-dead-batch*: bytes received in it; *rounds-dead-batch*: its rounds; *cpu-party-dead-batch*: its work; *bytes-failed-run*: bytes sent for accounts on a run for u; *in-bytes-failed-run*: bytes received for them; *rounds-failed-run*: their rounds; *cpu-party-failed-run*: their work; *store-pool*: the items after a batch, counted as if packed (in memory they take about 1.5 times as much), at the fullest holder (a preparer that does not sign keeps a batch whole until it is used up, so it holds two).

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh frazil-robust 3-of-4 5-of-7 7-of-10` | measured, 8 | `1fd43eff879d` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil-robust 9-of-13` | measured, 8 | `1fd43eff879d` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil-robust 11-of-16 runs=1 firsts=2` | measured, 8 | `1fd43eff879d` |
| <a id="run-4"></a>4 | `taskset -c 0-18 bash code/bench.sh frazil-robust 13-of-19 firsts=1` | measured, 19 | `1fd43eff879d` |
| <a id="run-5"></a>5 | `taskset -c 0-15 bash code/bench.sh frazil-robust 13-of-19 out=0 firsts=0 disputes=none streams=keccak` | measured, 16 | `1fd43eff879d` |
| <a id="run-6"></a>6 | `taskset -c 0-24 bash code/bench.sh frazil-robust 17-of-25 out=0 firsts=1 disputes=none batches=3` | measured, 25 | `1fd43eff879d` |
| <a id="run-7"></a>7 | `taskset -c 0-24 bash code/bench.sh frazil-robust 17-of-25 out=8 firsts=1 disputes=none` | measured, 25 | `1fd43eff879d` |
| <a id="run-8"></a>8 | `taskset -c 0-24 bash code/bench.sh frazil-robust 17-of-25 out=0 firsts=0 disputes=none streams=keccak batches=2` | measured, 25 | `1fd43eff879d` |

<a id="t3-n4-f1-out0-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 2, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-out0-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 150 kB | 141 kB | 283 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-out0-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 71.6 ms | 71 ms | 72.6 ms | median | 16 |

<a id="t3-n4-f1-out1-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n4-f1-out1-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 389 kB | 345 kB | 692 kB | mean | 16 |
| <a id="wall-first-t3-n4-f1-out1-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 394 ms | 375 ms | 400 ms | median | 16 |

<a id="t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.551 | 0.545 | 0.557 | mean | 838 |
| <a id="attempts-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.81 | 1.79 | 1.83 | mean | 462 |
| <a id="attempts-used-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.81 | 1.79 | 1.83 | mean | 462 |
| <a id="bodies-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.31 | 3.3 | 3.31 | mean | 462 |
| <a id="bytes-attempt-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 30.2 kB | 30.2 kB | 30.2 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 63.4 kB | 62.6 kB | 64.1 kB | mean | 462 |
| <a id="bytes-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 56.5 kB | 55.8 kB | 57.3 kB | mean | 462 |
| <a id="bytes-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.81 kB | 6.81 kB | 6.81 kB | mean | 462 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 420 kB | 415 kB | 425 kB | mean | 462 |
| <a id="coordinator-bytes-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 419 kB | 414 kB | 424 kB | mean | 462 |
| <a id="coordinator-bytes-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 922 B | 918 B | 927 B | mean | 462 |
| <a id="cpu-coordinator-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 17.9 ms | 17.8 ms | 17.9 ms | median | 462 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.98 ms | 1.96 ms | 2 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.42 ms | 2.41 ms | 2.44 ms | median | 462 |
| <a id="cpu-coordinator-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.5 ms | 15.4 ms | 15.5 ms | median | 462 |
| <a id="cpu-party-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 24.6 ms | 24.5 ms | 24.7 ms | median | 462 |
| <a id="cpu-party-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 12 ms | 11.8 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 20.6 ms | 20.5 ms | 20.7 ms | median | 462 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.3 ms | 11.2 ms | 11.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 8.91 ms | 8.79 ms | 9.02 ms | median | 462 |
| <a id="cpu-party-mean-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.6 ms | 15.6 ms | 15.6 ms | median | 462 |
| <a id="cpu-party-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.97 ms | 8.88 ms | 9.06 ms | median | 462 |
| <a id="cpu-party-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.6 ms | 15.6 ms | 15.7 ms | median | 462 |
| <a id="format-rate-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.977 | 0.97 | 0.983 | mean | 473 |
| <a id="in-bytes-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 105 kB | 104 kB | 106 kB | mean | 462 |
| <a id="in-bytes-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 103 kB | 106 kB | mean | 462 |
| <a id="in-bytes-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 307 B | 306 B | 309 B | mean | 462 |
| <a id="kits-used-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.36 | 6.36 | 6.37 | mean | 462 |
| <a id="lists-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.03 | mean | 462 |
| <a id="rounds-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.14 | 3.16 | mean | 462 |
| <a id="rounds-online-p90-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 462 |
| <a id="store-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 71.8 kB | 71.8 kB | 71.8 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store-pool | 623 kB | 623 kB | 623 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.564 | 0.562 | 0.567 | mean | 838 |
| <a id="verify-bytes-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 42.8 ms | 42.6 ms | 43 ms | median | 462 |
| <a id="wall-keygen-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 14.2 ms | 14 ms | 14.4 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.7 ms | 11.5 ms | 11.8 ms | median | 462 |
| <a id="wall-online-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.1 ms | 31.1 ms | 31.2 ms | median | 462 |
| <a id="wall-online-p90-t3-n4-f1-out0-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 34.4 ms | 29.3 ms | 63.5 ms | p90 | 462 |

<a id="t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 4, f = 1, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.592 | 0.588 | 0.597 | mean | 834 |
| <a id="attempts-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.69 | 1.67 | 1.7 | mean | 494 |
| <a id="attempts-used-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.69 | 1.67 | 1.7 | mean | 494 |
| <a id="bodies-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.23 | 3.17 | 3.29 | mean | 494 |
| <a id="bytes-attempt-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 60.7 kB | 60.7 kB | 60.7 kB | mean | 864 |
| <a id="bytes-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 71.9 kB | 71.9 kB | 71.9 kB | mean | 2 |
| <a id="bytes-later-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 113 kB | 112 kB | 114 kB | mean | 494 |
| <a id="bytes-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 106 kB | 105 kB | 107 kB | mean | 494 |
| <a id="bytes-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.66 kB | 6.53 kB | 6.78 kB | mean | 494 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 402 kB | 402 kB | 402 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 308 kB | 306 kB | 311 kB | mean | 494 |
| <a id="coordinator-bytes-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 308 kB | 305 kB | 310 kB | mean | 494 |
| <a id="coordinator-bytes-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 912 B | 911 B | 913 B | mean | 494 |
| <a id="cpu-coordinator-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 16.8 ms | 16.8 ms | 16.9 ms | median | 494 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.92 ms | 1.89 ms | 1.96 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.6 ms | 1.59 ms | 1.6 ms | median | 494 |
| <a id="cpu-coordinator-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.2 ms | 15.2 ms | 15.3 ms | median | 494 |
| <a id="cpu-party-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 111 ms | 111 ms | 112 ms | median | 494 |
| <a id="cpu-party-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 11.9 ms | 11.8 ms | 11.9 ms | median | 2 |
| <a id="cpu-party-mean-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 111 ms | 111 ms | 111 ms | median | 494 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.3 ms | 11.3 ms | 11.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 95.8 ms | 95.7 ms | 96 ms | median | 494 |
| <a id="cpu-party-mean-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 494 |
| <a id="cpu-party-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 96.1 ms | 95.9 ms | 96.4 ms | median | 494 |
| <a id="cpu-party-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 494 |
| <a id="format-rate-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.99 | 0.984 | 0.996 | mean | 499 |
| <a id="in-bytes-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 2 |
| <a id="in-bytes-later-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 103 kB | 102 kB | 104 kB | mean | 494 |
| <a id="in-bytes-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 103 kB | 102 kB | 103 kB | mean | 494 |
| <a id="in-bytes-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 304 B | 304 B | 304 B | mean | 494 |
| <a id="kits-used-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.25 | 6.22 | 6.28 | mean | 494 |
| <a id="lists-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1.01 | 1.02 | mean | 494 |
| <a id="rounds-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 24 |
| <a id="rounds-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.1 | 3.09 | 3.11 | mean | 494 |
| <a id="rounds-online-p90-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 8 | p90 | 494 |
| <a id="store-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 71.8 kB | 71.8 kB | 71.8 kB | mean | 2 |
| <a id="store-pool-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 442 kB | 442 kB | 442 kB | mean | 1 |
| <a id="test-rate-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.598 | 0.59 | 0.607 | mean | 834 |
| <a id="verify-bytes-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 130 ms | 129 ms | 130 ms | median | 494 |
| <a id="wall-keygen-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 13.9 ms | 13.9 ms | 14 ms | median | 2 |
| <a id="wall-offline-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 99.1 ms | 98.8 ms | 99.4 ms | median | 494 |
| <a id="wall-online-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 30.7 ms | 30.7 ms | 30.7 ms | median | 494 |
| <a id="wall-online-p90-t3-n4-f1-out1-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 30.3 ms | 29.4 ms | 73.8 ms | p90 | 494 |

<a id="t3-n4-f1-out0-batch36"></a>

## t = 3, n = 4, f = 1, out = 0, batch = 36

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t3-n4-f1-out0-batch36"></a>bytes-dead-batch | 8.34 kB | 8.34 kB | 8.34 kB | mean | 1 |
| <a id="bytes-dispute-t3-n4-f1-out0-batch36"></a>bytes-dispute | 5.32 kB | 5.32 kB | 5.32 kB | mean | 1 |
| <a id="bytes-failed-run-t3-n4-f1-out0-batch36"></a>bytes-failed-run | 38.4 kB | 38.4 kB | 38.4 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t3-n4-f1-out0-batch36"></a>cpu-party-dead-batch | 15.2 ms | 15.2 ms | 15.2 ms | median | 1 |
| <a id="cpu-party-dispute-t3-n4-f1-out0-batch36"></a>cpu-party-dispute | 2.14 ms | 2.14 ms | 2.14 ms | median | 1 |
| <a id="cpu-party-failed-run-t3-n4-f1-out0-batch36"></a>cpu-party-failed-run | 1.37 s | 1.37 s | 1.37 s | median | 1 |
| <a id="in-bytes-dead-batch-t3-n4-f1-out0-batch36"></a>in-bytes-dead-batch | 2.47 kB | 2.47 kB | 2.47 kB | mean | 1 |
| <a id="in-bytes-dispute-t3-n4-f1-out0-batch36"></a>in-bytes-dispute | 10.9 kB | 10.9 kB | 10.9 kB | mean | 1 |
| <a id="in-bytes-failed-run-t3-n4-f1-out0-batch36"></a>in-bytes-failed-run | 21.1 kB | 21.1 kB | 21.1 kB | mean | 1 |
| <a id="rounds-dead-batch-t3-n4-f1-out0-batch36"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t3-n4-f1-out0-batch36"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t3-n4-f1-out0-batch36"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t5-n7-f2-out0-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 3, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-out0-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 146 kB | 146 kB | 146 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-out0-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 100 ms | 99.5 ms | 102 ms | median | 16 |

<a id="t5-n7-f2-out1-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 2, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-out1-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 258 kB | 229 kB | 458 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-out1-audited1-width3-ahead0-length3-batch4-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 584 ms | 572 ms | 590 ms | median | 16 |

<a id="t5-n7-f2-out2-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 2, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-out2-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 409 kB | 345 kB | 690 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-out2-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 411 ms | 401 ms | 421 ms | median | 16 |

<a id="t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.578 | 0.543 | 0.613 | mean | 839 |
| <a id="attempts-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.73 | 1.63 | 1.84 | mean | 485 |
| <a id="attempts-used-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.73 | 1.63 | 1.84 | mean | 485 |
| <a id="bodies-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.32 | 3.25 | 3.39 | mean | 485 |
| <a id="bytes-attempt-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 21.3 kB | 21.2 kB | 21.3 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 43 kB | 40.8 kB | 45.5 kB | mean | 485 |
| <a id="bytes-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 37.9 kB | 35.7 kB | 40.2 kB | mean | 485 |
| <a id="bytes-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.12 kB | 5.02 kB | 5.24 kB | mean | 485 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 702 kB | 663 kB | 746 kB | mean | 485 |
| <a id="coordinator-bytes-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 700 kB | 661 kB | 745 kB | mean | 485 |
| <a id="coordinator-bytes-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.54 kB | 1.53 kB | 1.55 kB | mean | 485 |
| <a id="cpu-coordinator-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.3 ms | 18.1 ms | 18.4 ms | median | 485 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.87 ms | 2.83 ms | 2.92 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.58 ms | 2.5 ms | 2.66 ms | median | 485 |
| <a id="cpu-coordinator-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.7 ms | 15.7 ms | 15.7 ms | median | 485 |
| <a id="cpu-party-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 26.1 ms | 25.7 ms | 26.4 ms | median | 485 |
| <a id="cpu-party-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 14.9 ms | 14.8 ms | 15 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 21.2 ms | 20.9 ms | 21.5 ms | median | 485 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 14.4 ms | 14.4 ms | 14.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.88 ms | 9.62 ms | 10.1 ms | median | 485 |
| <a id="cpu-party-mean-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.8 ms | 15.8 ms | 15.9 ms | median | 485 |
| <a id="cpu-party-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 10.1 ms | 9.87 ms | 10.4 ms | median | 485 |
| <a id="cpu-party-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.9 ms | 15.9 ms | 16 ms | median | 485 |
| <a id="format-rate-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.974 | 0.977 | mean | 497 |
| <a id="in-bytes-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 100 kB | 94.7 kB | 107 kB | mean | 485 |
| <a id="in-bytes-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 100 kB | 94.4 kB | 106 kB | mean | 485 |
| <a id="in-bytes-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 308 B | 307 B | 309 B | mean | 485 |
| <a id="kits-used-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.37 | 6.3 | 6.45 | mean | 485 |
| <a id="lists-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.03 | mean | 485 |
| <a id="rounds-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.13 | 3.18 | mean | 485 |
| <a id="rounds-online-p90-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 485 |
| <a id="store-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 624 kB | 624 kB | 624 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.592 | 0.557 | 0.628 | mean | 839 |
| <a id="verify-bytes-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 44.7 ms | 44.2 ms | 45.2 ms | median | 485 |
| <a id="wall-keygen-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 18.3 ms | 18.3 ms | 18.4 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 12.9 ms | 12.6 ms | 13.3 ms | median | 485 |
| <a id="wall-online-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.8 ms | 31.7 ms | 31.9 ms | median | 485 |
| <a id="wall-online-p90-t5-n7-f2-out0-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 31.6 ms | 29.8 ms | 89.7 ms | p90 | 485 |

<a id="t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.579 | 0.554 | 0.605 | mean | 837 |
| <a id="attempts-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.73 | 1.65 | 1.8 | mean | 485 |
| <a id="attempts-used-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.73 | 1.65 | 1.8 | mean | 485 |
| <a id="bodies-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.31 | 3.27 | 3.35 | mean | 485 |
| <a id="bytes-attempt-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 33.2 kB | 33.2 kB | 33.2 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 64.3 kB | 62.3 kB | 66.5 kB | mean | 485 |
| <a id="bytes-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 59.2 kB | 57.2 kB | 61.3 kB | mean | 485 |
| <a id="bytes-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.11 kB | 5.06 kB | 5.17 kB | mean | 485 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 629 kB | 608 kB | 652 kB | mean | 485 |
| <a id="coordinator-bytes-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 628 kB | 607 kB | 651 kB | mean | 485 |
| <a id="coordinator-bytes-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.55 kB | 1.53 kB | 1.57 kB | mean | 485 |
| <a id="cpu-coordinator-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.1 ms | 18.1 ms | 18.2 ms | median | 485 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.74 ms | 2.72 ms | 2.75 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.48 ms | 2.47 ms | 2.5 ms | median | 485 |
| <a id="cpu-coordinator-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.7 ms | 15.6 ms | 15.7 ms | median | 485 |
| <a id="cpu-party-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 121 ms | 120 ms | 122 ms | median | 485 |
| <a id="cpu-party-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 15 ms | 14.9 ms | 15.1 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 118 ms | 117 ms | 119 ms | median | 485 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 14.3 ms | 14.2 ms | 14.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 105 ms | 104 ms | 106 ms | median | 485 |
| <a id="cpu-party-mean-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.8 ms | 15.7 ms | 15.9 ms | median | 485 |
| <a id="cpu-party-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 106 ms | 104 ms | 107 ms | median | 485 |
| <a id="cpu-party-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.9 ms | 15.8 ms | 15.9 ms | median | 485 |
| <a id="format-rate-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.97 | 0.955 | 0.984 | mean | 500 |
| <a id="in-bytes-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 105 kB | 101 kB | 109 kB | mean | 485 |
| <a id="in-bytes-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 101 kB | 108 kB | mean | 485 |
| <a id="in-bytes-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 309 B | 305 B | 314 B | mean | 485 |
| <a id="kits-used-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.4 | 6.31 | 6.49 | mean | 485 |
| <a id="lists-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.05 | mean | 485 |
| <a id="rounds-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.16 | 3.12 | 3.21 | mean | 485 |
| <a id="rounds-online-p90-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 485 |
| <a id="store-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store-pool | 624 kB | 624 kB | 624 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.597 | 0.581 | 0.614 | mean | 837 |
| <a id="verify-bytes-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.5 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 142 ms | 141 ms | 143 ms | median | 485 |
| <a id="wall-keygen-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 18.2 ms | 18 ms | 18.3 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 110 ms | 109 ms | 111 ms | median | 485 |
| <a id="wall-online-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.8 ms | 31.7 ms | 32 ms | median | 485 |
| <a id="wall-online-p90-t5-n7-f2-out1-audited1-width3-ahead3-length9-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 35 ms | 29.6 ms | 91.4 ms | p90 | 485 |

<a id="t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 5, n = 7, f = 2, out = 2, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.579 | 0.575 | 0.583 | mean | 833 |
| <a id="attempts-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.73 | 1.72 | 1.74 | mean | 482 |
| <a id="attempts-used-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.73 | 1.72 | 1.74 | mean | 482 |
| <a id="bodies-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.27 | 3.25 | 3.28 | mean | 482 |
| <a id="bytes-attempt-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 60.7 kB | 60.7 kB | 60.7 kB | mean | 864 |
| <a id="bytes-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="bytes-later-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 114 kB | 113 kB | 115 kB | mean | 482 |
| <a id="bytes-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 109 kB | 108 kB | 110 kB | mean | 482 |
| <a id="bytes-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.05 kB | 5.02 kB | 5.07 kB | mean | 482 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 743 kB | 743 kB | 743 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 528 kB | 523 kB | 532 kB | mean | 482 |
| <a id="coordinator-bytes-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 526 kB | 522 kB | 530 kB | mean | 482 |
| <a id="coordinator-bytes-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.53 kB | 1.53 kB | 1.53 kB | mean | 482 |
| <a id="cpu-coordinator-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.3 ms | 18.2 ms | 18.3 ms | median | 482 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.71 ms | 2.67 ms | 2.75 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.88 ms | 2.87 ms | 2.89 ms | median | 482 |
| <a id="cpu-coordinator-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.3 ms | 15.4 ms | median | 482 |
| <a id="cpu-party-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 114 ms | 112 ms | 115 ms | median | 482 |
| <a id="cpu-party-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 14.8 ms | 14.8 ms | 14.8 ms | median | 2 |
| <a id="cpu-party-mean-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 113 ms | 112 ms | 114 ms | median | 482 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 14.2 ms | 14.2 ms | 14.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 97.7 ms | 96.4 ms | 99 ms | median | 482 |
| <a id="cpu-party-mean-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 482 |
| <a id="cpu-party-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 98.3 ms | 96.9 ms | 99.8 ms | median | 482 |
| <a id="cpu-party-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.6 ms | 15.5 ms | 15.6 ms | median | 482 |
| <a id="format-rate-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.984 | 0.984 | 0.984 | mean | 490 |
| <a id="in-bytes-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 105 kB | 106 kB | mean | 482 |
| <a id="in-bytes-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 104 kB | 106 kB | mean | 482 |
| <a id="in-bytes-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 305 B | 305 B | 305 B | mean | 482 |
| <a id="kits-used-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.3 | 6.3 | 6.31 | mean | 482 |
| <a id="lists-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 482 |
| <a id="rounds-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 24 |
| <a id="rounds-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.12 | 3.12 | 3.13 | mean | 482 |
| <a id="rounds-online-p90-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 482 |
| <a id="store-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 398 kB | 398 kB | 398 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.588 | 0.584 | 0.592 | mean | 833 |
| <a id="verify-bytes-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 134 ms | 133 ms | 136 ms | median | 482 |
| <a id="wall-keygen-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 18 ms | 18 ms | 18.1 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 103 ms | 102 ms | 105 ms | median | 482 |
| <a id="wall-online-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.1 ms | 31 ms | 31.2 ms | median | 482 |
| <a id="wall-online-p90-t5-n7-f2-out2-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 30.5 ms | 29.5 ms | 73.5 ms | p90 | 482 |

<a id="t5-n7-f2-out0-batch36"></a>

## t = 5, n = 7, f = 2, out = 0, batch = 36

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t5-n7-f2-out0-batch36"></a>bytes-dead-batch | 8.38 kB | 8.38 kB | 8.38 kB | mean | 1 |
| <a id="bytes-dispute-t5-n7-f2-out0-batch36"></a>bytes-dispute | 5.61 kB | 5.61 kB | 5.61 kB | mean | 1 |
| <a id="bytes-failed-run-t5-n7-f2-out0-batch36"></a>bytes-failed-run | 43.8 kB | 43.8 kB | 43.8 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t5-n7-f2-out0-batch36"></a>cpu-party-dead-batch | 17.7 ms | 17.7 ms | 17.7 ms | median | 1 |
| <a id="cpu-party-dispute-t5-n7-f2-out0-batch36"></a>cpu-party-dispute | 3.04 ms | 3.04 ms | 3.04 ms | median | 1 |
| <a id="cpu-party-failed-run-t5-n7-f2-out0-batch36"></a>cpu-party-failed-run | 3.03 s | 3.03 s | 3.03 s | median | 1 |
| <a id="in-bytes-dead-batch-t5-n7-f2-out0-batch36"></a>in-bytes-dead-batch | 4.77 kB | 4.77 kB | 4.77 kB | mean | 1 |
| <a id="in-bytes-dispute-t5-n7-f2-out0-batch36"></a>in-bytes-dispute | 21.1 kB | 21.1 kB | 21.1 kB | mean | 1 |
| <a id="in-bytes-failed-run-t5-n7-f2-out0-batch36"></a>in-bytes-failed-run | 41.7 kB | 41.7 kB | 41.7 kB | mean | 1 |
| <a id="rounds-dead-batch-t5-n7-f2-out0-batch36"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t5-n7-f2-out0-batch36"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t5-n7-f2-out0-batch36"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t7-n10-f3-out0-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 4, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-out0-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 109 kB | 91.7 kB | 275 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-out0-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 123 ms | 123 ms | 124 ms | median | 16 |

<a id="t7-n10-f3-out1-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 3, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-out1-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 235 kB | 235 kB | 235 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-out1-audited1-width3-ahead0-length3-batch4-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 742 ms | 733 ms | 753 ms | median | 16 |

<a id="t7-n10-f3-out3-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 3, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-out3-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 348 kB | 348 kB | 348 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-out3-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 406 ms | 393 ms | 417 ms | median | 16 |

<a id="t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.552 | 0.55 | 0.554 | mean | 835 |
| <a id="attempts-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.81 | 1.81 | 1.82 | mean | 461 |
| <a id="attempts-used-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.81 | 1.81 | 1.82 | mean | 461 |
| <a id="bodies-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.4 | 3.38 | 3.42 | mean | 461 |
| <a id="bytes-attempt-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 17.3 kB | 17.3 kB | 17.3 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 36.9 kB | 36.8 kB | 37 kB | mean | 461 |
| <a id="bytes-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 32.4 kB | 32.3 kB | 32.4 kB | mean | 461 |
| <a id="bytes-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.52 kB | 4.5 kB | 4.55 kB | mean | 461 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.06 MB | 1.05 MB | 1.06 MB | mean | 461 |
| <a id="coordinator-bytes-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.05 MB | 1.05 MB | 1.06 MB | mean | 461 |
| <a id="coordinator-bytes-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.18 kB | 2.18 kB | 2.18 kB | mean | 461 |
| <a id="cpu-coordinator-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.9 ms | 18.9 ms | 19 ms | median | 461 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.5 ms | 3.5 ms | 3.5 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.21 ms | 3.21 ms | 3.22 ms | median | 461 |
| <a id="cpu-coordinator-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.7 ms | 15.7 ms | 15.8 ms | median | 461 |
| <a id="cpu-party-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 29.1 ms | 29.1 ms | 29.2 ms | median | 461 |
| <a id="cpu-party-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 19.9 ms | 19.9 ms | 19.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 24.2 ms | 24.2 ms | 24.3 ms | median | 461 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 19.3 ms | 19.3 ms | 19.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 13 ms | 13 ms | 13 ms | median | 461 |
| <a id="cpu-party-mean-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 16 ms | 16 ms | 16.1 ms | median | 461 |
| <a id="cpu-party-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 13.2 ms | 13.1 ms | 13.2 ms | median | 461 |
| <a id="cpu-party-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 16.1 ms | 16 ms | 16.1 ms | median | 461 |
| <a id="format-rate-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.968 | 0.967 | 0.97 | mean | 476 |
| <a id="in-bytes-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 106 kB | 106 kB | mean | 461 |
| <a id="in-bytes-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 105 kB | 105 kB | 106 kB | mean | 461 |
| <a id="in-bytes-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 311 B | 311 B | 311 B | mean | 461 |
| <a id="kits-used-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.48 | 6.45 | 6.5 | mean | 461 |
| <a id="lists-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 461 |
| <a id="rounds-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.2 | 3.19 | 3.2 | mean | 461 |
| <a id="rounds-online-p90-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 461 |
| <a id="store-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store-pool | 624 kB | 624 kB | 624 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.57 | 0.567 | 0.573 | mean | 835 |
| <a id="verify-bytes-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 103 µs | median | 1984 |
| <a id="wall-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 48.7 ms | 48.7 ms | 48.8 ms | median | 461 |
| <a id="wall-keygen-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 24.3 ms | 24.2 ms | 24.4 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 16.8 ms | 16.7 ms | 16.8 ms | median | 461 |
| <a id="wall-online-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 32 ms | 31.9 ms | 32 ms | median | 461 |
| <a id="wall-online-p90-t7-n10-f3-out0-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 44.4 ms | 29.6 ms | 89 ms | p90 | 461 |

<a id="t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.591 | 0.589 | 0.594 | mean | 837 |
| <a id="attempts-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.69 | 1.68 | 1.7 | mean | 495 |
| <a id="attempts-used-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.69 | 1.68 | 1.7 | mean | 495 |
| <a id="bodies-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.28 | 3.26 | 3.31 | mean | 495 |
| <a id="bytes-attempt-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 24.4 kB | 24.4 kB | 24.4 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 46.9 kB | 46.6 kB | 47.3 kB | mean | 495 |
| <a id="bytes-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 42.6 kB | 42.2 kB | 43 kB | mean | 495 |
| <a id="bytes-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.38 kB | 4.34 kB | 4.42 kB | mean | 495 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 927 kB | 918 kB | 936 kB | mean | 495 |
| <a id="coordinator-bytes-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 924 kB | 915 kB | 934 kB | mean | 495 |
| <a id="coordinator-bytes-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.16 kB | 2.14 kB | 2.17 kB | mean | 495 |
| <a id="cpu-coordinator-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.9 ms | 18.9 ms | 19 ms | median | 495 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.56 ms | 3.55 ms | 3.56 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.51 ms | 3.47 ms | 3.55 ms | median | 495 |
| <a id="cpu-coordinator-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.5 ms | median | 495 |
| <a id="cpu-party-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 122 ms | 122 ms | 123 ms | median | 495 |
| <a id="cpu-party-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 19.9 ms | 19.9 ms | 20 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 117 ms | 116 ms | 118 ms | median | 495 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 19.5 ms | 19.5 ms | 19.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 105 ms | 104 ms | 106 ms | median | 495 |
| <a id="cpu-party-mean-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.7 ms | 15.7 ms | 15.8 ms | median | 495 |
| <a id="cpu-party-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 107 ms | 106 ms | 107 ms | median | 495 |
| <a id="cpu-party-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.8 ms | 15.7 ms | 15.8 ms | median | 495 |
| <a id="format-rate-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.969 | 0.984 | mean | 507 |
| <a id="in-bytes-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 103 kB | 102 kB | 104 kB | mean | 495 |
| <a id="in-bytes-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 103 kB | 102 kB | 104 kB | mean | 495 |
| <a id="in-bytes-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 308 B | 306 B | 310 B | mean | 495 |
| <a id="kits-used-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.36 | 6.31 | 6.41 | mean | 495 |
| <a id="lists-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.03 | mean | 495 |
| <a id="rounds-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.12 | 3.17 | mean | 495 |
| <a id="rounds-online-p90-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 495 |
| <a id="store-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.606 | 0.599 | 0.613 | mean | 837 |
| <a id="verify-bytes-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.4 µs | 99.3 µs | 99.6 µs | median | 1984 |
| <a id="wall-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 147 ms | 145 ms | 148 ms | median | 495 |
| <a id="wall-keygen-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 24.4 ms | 24.3 ms | 24.4 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 115 ms | 114 ms | 116 ms | median | 495 |
| <a id="wall-online-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.5 ms | 31.4 ms | 31.6 ms | median | 495 |
| <a id="wall-online-p90-t7-n10-f3-out1-audited1-width3-ahead3-length9-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 34.3 ms | 29.6 ms | 74.3 ms | p90 | 495 |

<a id="t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, out = 3, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.575 | 0.567 | 0.584 | mean | 836 |
| <a id="attempts-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.74 | 1.71 | 1.76 | mean | 481 |
| <a id="attempts-used-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.74 | 1.71 | 1.76 | mean | 481 |
| <a id="bodies-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.29 | 3.26 | 3.33 | mean | 481 |
| <a id="bytes-attempt-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 61.1 kB | 61.1 kB | 61.1 kB | mean | 864 |
| <a id="bytes-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 114 kB | 113 kB | 115 kB | mean | 481 |
| <a id="bytes-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 110 kB | 109 kB | 111 kB | mean | 481 |
| <a id="bytes-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.39 kB | 4.34 kB | 4.43 kB | mean | 481 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.13 MB | 1.13 MB | 1.13 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 741 kB | 734 kB | 749 kB | mean | 481 |
| <a id="coordinator-bytes-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 739 kB | 731 kB | 747 kB | mean | 481 |
| <a id="coordinator-bytes-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.13 kB | 2.11 kB | 2.15 kB | mean | 481 |
| <a id="cpu-coordinator-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18 ms | 17.9 ms | 18 ms | median | 481 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.5 ms | 3.49 ms | 3.51 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.62 ms | 2.6 ms | 2.63 ms | median | 481 |
| <a id="cpu-coordinator-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.3 ms | 15.3 ms | 15.4 ms | median | 481 |
| <a id="cpu-party-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 116 ms | 116 ms | 117 ms | median | 481 |
| <a id="cpu-party-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 19.9 ms | 19.9 ms | 20 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 116 ms | 115 ms | 116 ms | median | 481 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 19.3 ms | 19.2 ms | 19.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 100 ms | 99.7 ms | 101 ms | median | 481 |
| <a id="cpu-party-mean-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 15.6 ms | 15.5 ms | 15.7 ms | median | 481 |
| <a id="cpu-party-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 101 ms | 100 ms | 101 ms | median | 481 |
| <a id="cpu-party-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 15.6 ms | 15.6 ms | 15.7 ms | median | 481 |
| <a id="format-rate-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.986 | 0.975 | 0.996 | mean | 488 |
| <a id="in-bytes-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 106 kB | 105 kB | 107 kB | mean | 481 |
| <a id="in-bytes-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 106 kB | 104 kB | 107 kB | mean | 481 |
| <a id="in-bytes-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 305 B | 302 B | 308 B | mean | 481 |
| <a id="kits-used-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.32 | 6.26 | 6.38 | mean | 481 |
| <a id="lists-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1 | 1.03 | mean | 481 |
| <a id="rounds-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 24 |
| <a id="rounds-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.13 | 3.09 | 3.16 | mean | 481 |
| <a id="rounds-online-p90-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 481 |
| <a id="store-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 415 kB | 415 kB | 415 kB | mean | 1 |
| <a id="test-rate-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.584 | 0.581 | 0.587 | mean | 836 |
| <a id="verify-bytes-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.7 µs | median | 1984 |
| <a id="wall-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 136 ms | 135 ms | 137 ms | median | 481 |
| <a id="wall-keygen-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 24 ms | 24 ms | 24.1 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 105 ms | 104 ms | 105 ms | median | 481 |
| <a id="wall-online-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 31.1 ms | 31 ms | 31.3 ms | median | 481 |
| <a id="wall-online-p90-t7-n10-f3-out3-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 30.1 ms | 29.5 ms | 59.7 ms | p90 | 481 |

<a id="t7-n10-f3-out0-batch36"></a>

## t = 7, n = 10, f = 3, out = 0, batch = 36

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t7-n10-f3-out0-batch36"></a>bytes-dead-batch | 8.43 kB | 8.43 kB | 8.43 kB | mean | 1 |
| <a id="bytes-dispute-t7-n10-f3-out0-batch36"></a>bytes-dispute | 5.89 kB | 5.89 kB | 5.89 kB | mean | 1 |
| <a id="bytes-failed-run-t7-n10-f3-out0-batch36"></a>bytes-failed-run | 48.2 kB | 48.2 kB | 48.2 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t7-n10-f3-out0-batch36"></a>cpu-party-dead-batch | 21 ms | 21 ms | 21 ms | median | 1 |
| <a id="cpu-party-dispute-t7-n10-f3-out0-batch36"></a>cpu-party-dispute | 7.84 ms | 7.84 ms | 7.84 ms | median | 1 |
| <a id="cpu-party-failed-run-t7-n10-f3-out0-batch36"></a>cpu-party-failed-run | 5.54 s | 5.54 s | 5.54 s | median | 1 |
| <a id="in-bytes-dead-batch-t7-n10-f3-out0-batch36"></a>in-bytes-dead-batch | 7.08 kB | 7.08 kB | 7.08 kB | mean | 1 |
| <a id="in-bytes-dispute-t7-n10-f3-out0-batch36"></a>in-bytes-dispute | 31.3 kB | 31.3 kB | 31.3 kB | mean | 1 |
| <a id="in-bytes-failed-run-t7-n10-f3-out0-batch36"></a>in-bytes-failed-run | 62.4 kB | 62.4 kB | 62.4 kB | mean | 1 |
| <a id="rounds-dead-batch-t7-n10-f3-out0-batch36"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t7-n10-f3-out0-batch36"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t7-n10-f3-out0-batch36"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t9-n13-f4-out0-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 5, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-out0-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 98.5 kB | 92.7 kB | 185 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-out0-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 262 ms | 258 ms | 268 ms | median | 16 |

<a id="t9-n13-f4-out1-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 4, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-out1-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 177 kB | 177 kB | 177 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-out1-audited1-width3-ahead0-length3-batch4-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 1.17 s | 1.16 s | 1.19 s | median | 16 |

<a id="t9-n13-f4-out4-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 4, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-out4-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 371 kB | 348 kB | 700 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-out4-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 592 ms | 589 ms | 601 ms | median | 16 |

<a id="t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.589 | 0.553 | 0.625 | mean | 542 |
| <a id="attempts-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.7 | 1.6 | 1.81 | mean | 319 |
| <a id="attempts-used-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.7 | 1.6 | 1.81 | mean | 319 |
| <a id="bodies-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.27 | 3.23 | 3.32 | mean | 319 |
| <a id="bytes-attempt-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 14.6 kB | 14.6 kB | 14.6 kB | mean | 560 |
| <a id="bytes-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 29.6 kB | 28.3 kB | 31.1 kB | mean | 319 |
| <a id="bytes-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 25.6 kB | 24.3 kB | 27 kB | mean | 319 |
| <a id="bytes-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.08 kB | 4.03 kB | 4.14 kB | mean | 319 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.29 MB | 1.23 MB | 1.36 MB | mean | 319 |
| <a id="coordinator-bytes-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.29 MB | 1.22 MB | 1.36 MB | mean | 319 |
| <a id="coordinator-bytes-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.78 kB | 2.76 kB | 2.81 kB | mean | 319 |
| <a id="cpu-coordinator-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 21.1 ms | 20.8 ms | 21.4 ms | median | 319 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.75 ms | 4.71 ms | 4.79 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.46 ms | 5.29 ms | 5.63 ms | median | 319 |
| <a id="cpu-coordinator-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.7 ms | 15.5 ms | 15.8 ms | median | 319 |
| <a id="cpu-party-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 58 ms | 56.6 ms | 59.4 ms | median | 319 |
| <a id="cpu-party-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 44.6 ms | 44.1 ms | 45 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 50 ms | 48.7 ms | 51.3 ms | median | 319 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 43.3 ms | 42.8 ms | 43.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 34.7 ms | 33.5 ms | 35.8 ms | median | 319 |
| <a id="cpu-party-mean-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 22.1 ms | 21.9 ms | 22.3 ms | median | 319 |
| <a id="cpu-party-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 35.9 ms | 34.7 ms | 37.2 ms | median | 319 |
| <a id="cpu-party-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 22.3 ms | 22.1 ms | 22.5 ms | median | 319 |
| <a id="format-rate-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.973 | 0.962 | 0.982 | mean | 328 |
| <a id="in-bytes-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 99.4 kB | 94.4 kB | 105 kB | mean | 319 |
| <a id="in-bytes-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 99.1 kB | 94.1 kB | 105 kB | mean | 319 |
| <a id="in-bytes-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 309 B | 306 B | 311 B | mean | 319 |
| <a id="kits-used-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.34 | 6.27 | 6.42 | mean | 319 |
| <a id="lists-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.04 | mean | 319 |
| <a id="rounds-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 16 |
| <a id="rounds-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.12 | 3.19 | mean | 319 |
| <a id="rounds-online-p90-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 319 |
| <a id="store-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 317 kB | 317 kB | 317 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 625 kB | 625 kB | 625 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.605 | 0.575 | 0.636 | mean | 542 |
| <a id="verify-bytes-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 81.7 ms | 79.8 ms | 83.7 ms | median | 319 |
| <a id="wall-keygen-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 50.8 ms | 50.3 ms | 51.4 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 43.1 ms | 41.5 ms | 44.7 ms | median | 319 |
| <a id="wall-online-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 38.7 ms | 38.3 ms | 39 ms | median | 319 |
| <a id="wall-online-p90-t9-n13-f4-out0-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 41.6 ms | 35.9 ms | 93.9 ms | p90 | 319 |

<a id="t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.592 | 0.588 | 0.596 | mean | 559 |
| <a id="attempts-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.69 | 1.68 | 1.7 | mean | 331 |
| <a id="attempts-used-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.69 | 1.68 | 1.7 | mean | 331 |
| <a id="bodies-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.34 | 3.31 | 3.36 | mean | 331 |
| <a id="bytes-attempt-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 19.7 kB | 19.7 kB | 19.7 kB | mean | 576 |
| <a id="bytes-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 38.4 kB | 38.1 kB | 38.7 kB | mean | 331 |
| <a id="bytes-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 34.2 kB | 34 kB | 34.5 kB | mean | 331 |
| <a id="bytes-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.16 kB | 4.13 kB | 4.19 kB | mean | 331 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.23 MB | 1.22 MB | 1.25 MB | mean | 331 |
| <a id="coordinator-bytes-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.23 MB | 1.22 MB | 1.24 MB | mean | 331 |
| <a id="coordinator-bytes-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.82 kB | 2.81 kB | 2.83 kB | mean | 331 |
| <a id="cpu-coordinator-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 20.3 ms | 20.2 ms | 20.3 ms | median | 331 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.66 ms | 4.63 ms | 4.69 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.47 ms | 4.41 ms | 4.53 ms | median | 331 |
| <a id="cpu-coordinator-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.8 ms | 15.8 ms | 15.8 ms | median | 331 |
| <a id="cpu-party-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 181 ms | 180 ms | 182 ms | median | 331 |
| <a id="cpu-party-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 45.2 ms | 44.4 ms | 45.9 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 173 ms | 172 ms | 175 ms | median | 331 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 42.2 ms | 42.2 ms | 42.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 157 ms | 156 ms | 158 ms | median | 331 |
| <a id="cpu-party-mean-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 22.3 ms | 22.3 ms | 22.4 ms | median | 331 |
| <a id="cpu-party-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 159 ms | 157 ms | 160 ms | median | 331 |
| <a id="cpu-party-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 22.5 ms | 22.4 ms | 22.6 ms | median | 331 |
| <a id="format-rate-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.957 | 0.954 | 0.959 | mean | 346 |
| <a id="in-bytes-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 103 kB | 102 kB | 104 kB | mean | 331 |
| <a id="in-bytes-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 103 kB | 102 kB | 104 kB | mean | 331 |
| <a id="in-bytes-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 313 B | 312 B | 314 B | mean | 331 |
| <a id="kits-used-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.46 | 6.44 | 6.49 | mean | 331 |
| <a id="lists-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.04 | 1.05 | mean | 331 |
| <a id="rounds-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 16 |
| <a id="rounds-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.21 | 3.2 | 3.22 | mean | 331 |
| <a id="rounds-online-p90-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 331 |
| <a id="store-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 317 kB | 317 kB | 317 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store-pool | 643 kB | 643 kB | 643 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.619 | 0.613 | 0.625 | mean | 559 |
| <a id="verify-bytes-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.8 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 209 ms | 208 ms | 210 ms | median | 331 |
| <a id="wall-keygen-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 50.7 ms | 49.9 ms | 51.5 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 170 ms | 169 ms | 171 ms | median | 331 |
| <a id="wall-online-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 38.9 ms | 38.8 ms | 39 ms | median | 331 |
| <a id="wall-online-p90-t9-n13-f4-out1-audited1-width3-ahead3-length9-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 53.2 ms | 35.6 ms | 107 ms | p90 | 331 |

<a id="t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 9, n = 13, f = 4, out = 4, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.569 | 0.529 | 0.609 | mean | 559 |
| <a id="attempts-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.76 | 1.64 | 1.89 | mean | 318 |
| <a id="attempts-used-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.76 | 1.64 | 1.89 | mean | 318 |
| <a id="bodies-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.35 | 3.32 | 3.39 | mean | 318 |
| <a id="bytes-attempt-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 60.9 kB | 60.9 kB | 60.9 kB | mean | 576 |
| <a id="bytes-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 96.5 kB | 96.5 kB | 96.5 kB | mean | 2 |
| <a id="bytes-later-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 115 kB | 107 kB | 123 kB | mean | 318 |
| <a id="bytes-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 110 kB | 103 kB | 118 kB | mean | 318 |
| <a id="bytes-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.17 kB | 4.13 kB | 4.21 kB | mean | 318 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.69 MB | 1.69 MB | 1.69 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 963 kB | 901 kB | 1.03 MB | mean | 318 |
| <a id="coordinator-bytes-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 960 kB | 898 kB | 1.03 MB | mean | 318 |
| <a id="coordinator-bytes-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.78 kB | 2.78 kB | 2.78 kB | mean | 318 |
| <a id="cpu-coordinator-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 18.9 ms | 18.8 ms | 19.1 ms | median | 318 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.57 ms | 4.55 ms | 4.6 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.25 ms | 3.14 ms | 3.37 ms | median | 318 |
| <a id="cpu-coordinator-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.7 ms | 15.7 ms | 15.7 ms | median | 318 |
| <a id="cpu-party-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 166 ms | 161 ms | 171 ms | median | 318 |
| <a id="cpu-party-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 42.9 ms | 42.9 ms | 43 ms | median | 2 |
| <a id="cpu-party-mean-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 165 ms | 160 ms | 170 ms | median | 318 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 41.9 ms | 41.9 ms | 42 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 143 ms | 138 ms | 148 ms | median | 318 |
| <a id="cpu-party-mean-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 22.1 ms | 22.1 ms | 22.2 ms | median | 318 |
| <a id="cpu-party-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 144 ms | 139 ms | 149 ms | median | 318 |
| <a id="cpu-party-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 22.2 ms | 22.2 ms | 22.2 ms | median | 318 |
| <a id="format-rate-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.972 | 0.971 | 0.974 | mean | 327 |
| <a id="in-bytes-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 107 kB | 100 kB | 115 kB | mean | 318 |
| <a id="in-bytes-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 107 kB | 99.8 kB | 115 kB | mean | 318 |
| <a id="in-bytes-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 309 B | 309 B | 309 B | mean | 318 |
| <a id="kits-used-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.42 | 6.41 | 6.43 | mean | 318 |
| <a id="lists-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 318 |
| <a id="rounds-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 2 |
| <a id="rounds-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 16 |
| <a id="rounds-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.17 | 3.16 | 3.18 | mean | 318 |
| <a id="rounds-online-p90-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 318 |
| <a id="store-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 317 kB | 317 kB | 317 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 462 kB | 462 kB | 462 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.585 | 0.543 | 0.627 | mean | 559 |
| <a id="verify-bytes-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.6 µs | 99.8 µs | median | 1984 |
| <a id="wall-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 187 ms | 182 ms | 193 ms | median | 318 |
| <a id="wall-keygen-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 48.8 ms | 48.7 ms | 48.8 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 149 ms | 144 ms | 155 ms | median | 318 |
| <a id="wall-online-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 38 ms | 38 ms | 38.1 ms | median | 318 |
| <a id="wall-online-p90-t9-n13-f4-out4-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 53.1 ms | 35.5 ms | 89.4 ms | p90 | 318 |

<a id="t9-n13-f4-out0-batch35"></a>

## t = 9, n = 13, f = 4, out = 0, batch = 35

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t9-n13-f4-out0-batch35"></a>bytes-dead-batch | 8.53 kB | 8.53 kB | 8.53 kB | mean | 1 |
| <a id="bytes-dispute-t9-n13-f4-out0-batch35"></a>bytes-dispute | 6.17 kB | 6.17 kB | 6.17 kB | mean | 1 |
| <a id="bytes-failed-run-t9-n13-f4-out0-batch35"></a>bytes-failed-run | 51.4 kB | 51.4 kB | 51.4 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t9-n13-f4-out0-batch35"></a>cpu-party-dead-batch | 52.7 ms | 52.7 ms | 52.7 ms | median | 1 |
| <a id="cpu-party-dispute-t9-n13-f4-out0-batch35"></a>cpu-party-dispute | 38 ms | 38 ms | 38 ms | median | 1 |
| <a id="cpu-party-failed-run-t9-n13-f4-out0-batch35"></a>cpu-party-failed-run | 8.53 s | 8.53 s | 8.53 s | median | 1 |
| <a id="in-bytes-dead-batch-t9-n13-f4-out0-batch35"></a>in-bytes-dead-batch | 9.38 kB | 9.38 kB | 9.38 kB | mean | 1 |
| <a id="in-bytes-dispute-t9-n13-f4-out0-batch35"></a>in-bytes-dispute | 41.5 kB | 41.5 kB | 41.5 kB | mean | 1 |
| <a id="in-bytes-failed-run-t9-n13-f4-out0-batch35"></a>in-bytes-failed-run | 83 kB | 83 kB | 83 kB | mean | 1 |
| <a id="rounds-dead-batch-t9-n13-f4-out0-batch35"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t9-n13-f4-out0-batch35"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t9-n13-f4-out0-batch35"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t11-n16-f5-out0-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 6, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t11-n16-f5-out0-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>bytes-first | 92.7 kB | 92.7 kB | 92.7 kB | mean | 2 |
| <a id="wall-first-t11-n16-f5-out0-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>wall-first | 532 ms | 529 ms | 534 ms | median | 2 |

<a id="t11-n16-f5-out1-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 5, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t11-n16-f5-out1-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 178 kB | 178 kB | 178 kB | mean | 2 |
| <a id="wall-first-t11-n16-f5-out1-audited1-width3-ahead0-length3-batch4-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 2.17 s | 2.16 s | 2.18 s | median | 2 |

<a id="t11-n16-f5-out5-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 5, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t11-n16-f5-out5-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 348 kB | 348 kB | 348 kB | mean | 2 |
| <a id="wall-first-t11-n16-f5-out5-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 1.31 s | 1.3 s | 1.32 s | median | 2 |

<a id="t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.612 | 0.612 | 0.612 | mean | 134 |
| <a id="attempts-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.63 | 1.63 | 1.63 | mean | 82 |
| <a id="attempts-used-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.63 | 1.63 | 1.63 | mean | 82 |
| <a id="bodies-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.15 | 3.15 | 3.15 | mean | 82 |
| <a id="bytes-attempt-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 17.3 kB | 17.3 kB | 17.3 kB | mean | 140 |
| <a id="bytes-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 169 kB | 169 kB | 169 kB | mean | 1 |
| <a id="bytes-later-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 33.4 kB | 33.4 kB | 33.4 kB | mean | 82 |
| <a id="bytes-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 29.5 kB | 29.5 kB | 29.5 kB | mean | 82 |
| <a id="bytes-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 3.87 kB | 3.87 kB | 3.87 kB | mean | 82 |
| <a id="coordinator-bytes-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="coordinator-bytes-later-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.52 MB | 1.52 MB | 1.52 MB | mean | 82 |
| <a id="coordinator-bytes-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.52 MB | 1.52 MB | 1.52 MB | mean | 82 |
| <a id="coordinator-bytes-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.37 kB | 3.37 kB | 3.37 kB | mean | 82 |
| <a id="cpu-coordinator-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 20.4 ms | 20.4 ms | 20.4 ms | median | 82 |
| <a id="cpu-coordinator-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 6.24 ms | 6.24 ms | 6.24 ms | median | 1 |
| <a id="cpu-coordinator-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.25 ms | 5.25 ms | 5.25 ms | median | 82 |
| <a id="cpu-coordinator-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.1 ms | 15.1 ms | 15.1 ms | median | 82 |
| <a id="cpu-party-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 307 ms | 307 ms | 307 ms | median | 82 |
| <a id="cpu-party-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 168 ms | 168 ms | 168 ms | median | 1 |
| <a id="cpu-party-mean-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 298 ms | 298 ms | 298 ms | median | 82 |
| <a id="cpu-party-mean-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 160 ms | 160 ms | 160 ms | median | 1 |
| <a id="cpu-party-mean-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 277 ms | 277 ms | 277 ms | median | 82 |
| <a id="cpu-party-mean-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 28 ms | 28 ms | 28 ms | median | 82 |
| <a id="cpu-party-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 279 ms | 279 ms | 279 ms | median | 82 |
| <a id="cpu-party-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 28.5 ms | 28.5 ms | 28.5 ms | median | 82 |
| <a id="format-rate-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.976 | 0.976 | mean | 84 |
| <a id="in-bytes-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="in-bytes-later-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 82 |
| <a id="in-bytes-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 101 kB | 101 kB | 101 kB | mean | 82 |
| <a id="in-bytes-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 306 B | 306 B | 306 B | mean | 82 |
| <a id="kits-used-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.22 | 6.22 | 6.22 | mean | 82 |
| <a id="lists-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 82 |
| <a id="rounds-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 4 |
| <a id="rounds-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.1 | 3.1 | 3.1 | mean | 82 |
| <a id="rounds-online-p90-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 82 |
| <a id="store-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="store-pool-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store-pool | 621 kB | 621 kB | 621 kB | mean | 1 |
| <a id="test-rate-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.627 | 0.627 | 0.627 | mean | 134 |
| <a id="verify-bytes-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.5 µs | 99.4 µs | 99.6 µs | median | 1984 |
| <a id="wall-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 347 ms | 347 ms | 347 ms | median | 82 |
| <a id="wall-keygen-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 179 ms | 179 ms | 179 ms | median | 1 |
| <a id="wall-offline-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 300 ms | 300 ms | 300 ms | median | 82 |
| <a id="wall-online-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 46.7 ms | 46.7 ms | 46.7 ms | median | 82 |
| <a id="wall-online-p90-t11-n16-f5-out1-audited1-width3-ahead3-length9-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 62.9 ms | 41.7 ms | 125 ms | p90 | 82 |

<a id="t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 6, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>accept | 0.583 | 0.583 | 0.583 | mean | 139 |
| <a id="attempts-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.72 | 1.72 | 1.72 | mean | 81 |
| <a id="attempts-used-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.72 | 1.72 | 1.72 | mean | 81 |
| <a id="bodies-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.41 | 3.41 | 3.41 | mean | 81 |
| <a id="bytes-attempt-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 12.6 kB | 12.6 kB | 12.6 kB | mean | 144 |
| <a id="bytes-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 169 kB | 169 kB | 169 kB | mean | 1 |
| <a id="bytes-later-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 26.5 kB | 26.5 kB | 26.5 kB | mean | 81 |
| <a id="bytes-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 22.4 kB | 22.4 kB | 22.4 kB | mean | 81 |
| <a id="bytes-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.17 kB | 4.17 kB | 4.17 kB | mean | 81 |
| <a id="coordinator-bytes-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="coordinator-bytes-later-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.61 MB | 1.61 MB | 1.61 MB | mean | 81 |
| <a id="coordinator-bytes-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.61 MB | 1.61 MB | 1.61 MB | mean | 81 |
| <a id="coordinator-bytes-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.47 kB | 3.47 kB | 3.47 kB | mean | 81 |
| <a id="cpu-coordinator-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 22 ms | 22 ms | 22 ms | median | 81 |
| <a id="cpu-coordinator-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 6.49 ms | 6.49 ms | 6.49 ms | median | 1 |
| <a id="cpu-coordinator-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 6.01 ms | 6.01 ms | 6.01 ms | median | 81 |
| <a id="cpu-coordinator-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 16 ms | 16 ms | 16 ms | median | 81 |
| <a id="cpu-party-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 134 ms | 134 ms | 134 ms | median | 81 |
| <a id="cpu-party-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 166 ms | 166 ms | 166 ms | median | 1 |
| <a id="cpu-party-mean-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 124 ms | 124 ms | 124 ms | median | 81 |
| <a id="cpu-party-mean-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 163 ms | 163 ms | 163 ms | median | 1 |
| <a id="cpu-party-mean-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 104 ms | 104 ms | 104 ms | median | 81 |
| <a id="cpu-party-mean-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 29.1 ms | 29.1 ms | 29.1 ms | median | 81 |
| <a id="cpu-party-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 104 ms | 104 ms | 104 ms | median | 81 |
| <a id="cpu-party-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 29.2 ms | 29.2 ms | 29.2 ms | median | 81 |
| <a id="format-rate-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.953 | 0.953 | 0.953 | mean | 85 |
| <a id="in-bytes-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="in-bytes-later-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 81 |
| <a id="in-bytes-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 101 kB | 101 kB | 101 kB | mean | 81 |
| <a id="in-bytes-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 315 B | 315 B | 315 B | mean | 81 |
| <a id="kits-used-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.56 | 6.56 | 6.56 | mean | 81 |
| <a id="lists-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 81 |
| <a id="rounds-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 4 |
| <a id="rounds-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.23 | 3.23 | 3.23 | mean | 81 |
| <a id="rounds-online-p90-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 4 | 3 | 6 | p90 | 81 |
| <a id="store-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>store | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="store-pool-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>store-pool | 642 kB | 642 kB | 642 kB | mean | 1 |
| <a id="test-rate-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.612 | 0.612 | 0.612 | mean | 139 |
| <a id="verify-bytes-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.8 µs | 99.6 µs | 100 µs | median | 1984 |
| <a id="wall-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall | 158 ms | 158 ms | 158 ms | median | 81 |
| <a id="wall-keygen-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 174 ms | 174 ms | 174 ms | median | 1 |
| <a id="wall-offline-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 112 ms | 112 ms | 112 ms | median | 81 |
| <a id="wall-online-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-online | 45.9 ms | 45.9 ms | 45.9 ms | median | 81 |
| <a id="wall-online-p90-t11-n16-f5-out0-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 62.7 ms | 41.7 ms | 83.8 ms | p90 | 81 |

<a id="t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 11, n = 16, f = 5, out = 5, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.583 | 0.583 | 0.583 | mean | 144 |
| <a id="attempts-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 84 |
| <a id="attempts-used-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.71 | 1.71 | 1.71 | mean | 84 |
| <a id="bodies-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.32 | 3.32 | 3.32 | mean | 84 |
| <a id="bytes-attempt-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 60.9 kB | 60.9 kB | 60.9 kB | mean | 144 |
| <a id="bytes-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 169 kB | 169 kB | 169 kB | mean | 1 |
| <a id="bytes-later-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 109 kB | 109 kB | 109 kB | mean | 84 |
| <a id="bytes-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 104 kB | 104 kB | 104 kB | mean | 84 |
| <a id="bytes-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.06 kB | 4.06 kB | 4.06 kB | mean | 84 |
| <a id="coordinator-bytes-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="coordinator-bytes-later-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.12 MB | 1.12 MB | 1.12 MB | mean | 84 |
| <a id="coordinator-bytes-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.11 MB | 1.11 MB | 1.11 MB | mean | 84 |
| <a id="coordinator-bytes-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 3.38 kB | 3.38 kB | 3.38 kB | mean | 84 |
| <a id="cpu-coordinator-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 19.1 ms | 19.1 ms | 19.1 ms | median | 84 |
| <a id="cpu-coordinator-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 6.46 ms | 6.46 ms | 6.46 ms | median | 1 |
| <a id="cpu-coordinator-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.6 ms | 3.6 ms | 3.6 ms | median | 84 |
| <a id="cpu-coordinator-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.5 ms | 15.5 ms | 15.5 ms | median | 84 |
| <a id="cpu-party-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 278 ms | 278 ms | 278 ms | median | 84 |
| <a id="cpu-party-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 182 ms | 182 ms | 182 ms | median | 1 |
| <a id="cpu-party-mean-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 276 ms | 276 ms | 276 ms | median | 84 |
| <a id="cpu-party-mean-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 161 ms | 161 ms | 161 ms | median | 1 |
| <a id="cpu-party-mean-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 248 ms | 248 ms | 248 ms | median | 84 |
| <a id="cpu-party-mean-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 28.3 ms | 28.3 ms | 28.3 ms | median | 84 |
| <a id="cpu-party-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 250 ms | 250 ms | 250 ms | median | 84 |
| <a id="cpu-party-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 28.4 ms | 28.4 ms | 28.4 ms | median | 84 |
| <a id="format-rate-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.977 | 0.977 | 0.977 | mean | 86 |
| <a id="in-bytes-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="in-bytes-later-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 84 |
| <a id="in-bytes-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 101 kB | 101 kB | 101 kB | mean | 84 |
| <a id="in-bytes-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 308 B | 308 B | 308 B | mean | 84 |
| <a id="kits-used-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.39 | 6.39 | 6.39 | mean | 84 |
| <a id="lists-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 84 |
| <a id="rounds-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 4 |
| <a id="rounds-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.15 | 3.15 | 3.15 | mean | 84 |
| <a id="rounds-online-p90-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3.7 | 3 | 6 | p90 | 84 |
| <a id="store-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 460 kB | 460 kB | 460 kB | mean | 1 |
| <a id="store-pool-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 425 kB | 425 kB | 425 kB | mean | 1 |
| <a id="test-rate-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.597 | 0.597 | 0.597 | mean | 144 |
| <a id="verify-bytes-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.6 µs | 99.8 µs | median | 1984 |
| <a id="wall-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 302 ms | 302 ms | 302 ms | median | 84 |
| <a id="wall-keygen-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 191 ms | 191 ms | 191 ms | median | 1 |
| <a id="wall-offline-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 257 ms | 257 ms | 257 ms | median | 84 |
| <a id="wall-online-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 44.4 ms | 44.4 ms | 44.4 ms | median | 84 |
| <a id="wall-online-p90-t11-n16-f5-out5-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 56.6 ms | 41.6 ms | 83.4 ms | p90 | 84 |

<a id="t11-n16-f5-out0-batch36"></a>

## t = 11, n = 16, f = 5, out = 0, batch = 36

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t11-n16-f5-out0-batch36"></a>bytes-dead-batch | 8.71 kB | 8.71 kB | 8.71 kB | mean | 1 |
| <a id="bytes-dispute-t11-n16-f5-out0-batch36"></a>bytes-dispute | 6.45 kB | 6.45 kB | 6.45 kB | mean | 1 |
| <a id="bytes-failed-run-t11-n16-f5-out0-batch36"></a>bytes-failed-run | 48.2 kB | 48.2 kB | 48.2 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t11-n16-f5-out0-batch36"></a>cpu-party-dead-batch | 69.2 ms | 69.2 ms | 69.2 ms | median | 1 |
| <a id="cpu-party-dispute-t11-n16-f5-out0-batch36"></a>cpu-party-dispute | 177 ms | 177 ms | 177 ms | median | 1 |
| <a id="cpu-party-failed-run-t11-n16-f5-out0-batch36"></a>cpu-party-failed-run | 14.8 s | 14.8 s | 14.8 s | median | 1 |
| <a id="in-bytes-dead-batch-t11-n16-f5-out0-batch36"></a>in-bytes-dead-batch | 11.7 kB | 11.7 kB | 11.7 kB | mean | 1 |
| <a id="in-bytes-dispute-t11-n16-f5-out0-batch36"></a>in-bytes-dispute | 51.6 kB | 51.6 kB | 51.6 kB | mean | 1 |
| <a id="in-bytes-failed-run-t11-n16-f5-out0-batch36"></a>in-bytes-failed-run | 105 kB | 105 kB | 105 kB | mean | 1 |
| <a id="rounds-dead-batch-t11-n16-f5-out0-batch36"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t11-n16-f5-out0-batch36"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t11-n16-f5-out0-batch36"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t13-n19-f6-out0-audited1-width3-ahead0-length3-batch4-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 7, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-out0-audited1-width3-ahead0-length3-batch4-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 92.7 kB | 92.7 kB | 92.7 kB | mean | 1 |
| <a id="wall-first-t13-n19-f6-out0-audited1-width3-ahead0-length3-batch4-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 2.07 s | 2.07 s | 2.07 s | median | 1 |

<a id="t13-n19-f6-out1-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 1, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 6, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-out1-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>bytes-first | 179 kB | 179 kB | 179 kB | mean | 1 |
| <a id="wall-first-t13-n19-f6-out1-audited1-width3-ahead0-length3-batch4-slots6-circuits-short-streams-aes-keygen-run"></a>wall-first | 8.55 s | 8.55 s | 8.55 s | median | 1 |

<a id="t13-n19-f6-out6-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 6, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f6-out6-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 349 kB | 349 kB | 349 kB | mean | 1 |
| <a id="wall-first-t13-n19-f6-out6-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 6.26 s | 6.26 s | 6.26 s | median | 1 |

<a id="t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.551 | 0.551 | 0.551 | mean | 69 |
| <a id="attempts-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.82 | 1.82 | 1.82 | mean | 38 |
| <a id="attempts-used-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.82 | 1.82 | 1.82 | mean | 38 |
| <a id="bodies-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.32 | 3.32 | 3.32 | mean | 38 |
| <a id="bytes-attempt-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 11.5 kB | 11.5 kB | 11.5 kB | mean | 70 |
| <a id="bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 25.2 kB | 25.2 kB | 25.2 kB | mean | 38 |
| <a id="bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 21.1 kB | 21.1 kB | 21.1 kB | mean | 38 |
| <a id="bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.08 kB | 4.08 kB | 4.08 kB | mean | 38 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.99 MB | 1.99 MB | 1.99 MB | mean | 38 |
| <a id="coordinator-bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.98 MB | 1.98 MB | 1.98 MB | mean | 38 |
| <a id="coordinator-bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 4 kB | 4 kB | 4 kB | mean | 38 |
| <a id="cpu-coordinator-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 23.2 ms | 23.2 ms | 23.2 ms | median | 38 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 17.1 ms | 17.1 ms | 17.1 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 7.68 ms | 7.68 ms | 7.68 ms | median | 38 |
| <a id="cpu-coordinator-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.6 ms | 15.6 ms | 15.6 ms | median | 38 |
| <a id="cpu-party-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 619 ms | 619 ms | 619 ms | median | 38 |
| <a id="cpu-party-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 983 ms | 983 ms | 983 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 586 ms | 586 ms | 586 ms | median | 38 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 952 ms | 952 ms | 952 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 541 ms | 541 ms | 541 ms | median | 38 |
| <a id="cpu-party-mean-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 65.8 ms | 65.8 ms | 65.8 ms | median | 38 |
| <a id="cpu-party-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 553 ms | 553 ms | 553 ms | median | 38 |
| <a id="cpu-party-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 66.3 ms | 66.3 ms | 66.3 ms | median | 38 |
| <a id="format-rate-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.974 | 0.974 | 0.974 | mean | 39 |
| <a id="in-bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 105 kB | 105 kB | 105 kB | mean | 38 |
| <a id="in-bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 104 kB | 104 kB | 104 kB | mean | 38 |
| <a id="in-bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 308 B | 308 B | 308 B | mean | 38 |
| <a id="kits-used-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.39 | 6.39 | 6.39 | mean | 38 |
| <a id="lists-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.03 | mean | 38 |
| <a id="rounds-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.16 | 3.16 | 3.16 | mean | 38 |
| <a id="store-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store-pool | 618 kB | 618 kB | 618 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.565 | 0.565 | 0.565 | mean | 69 |
| <a id="verify-bytes-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.4 µs | 99.3 µs | 99.6 µs | median | 1984 |
| <a id="wall-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 649 ms | 649 ms | 649 ms | median | 38 |
| <a id="wall-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 1.01 s | 1.01 s | 1.01 s | median | 1 |
| <a id="wall-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 566 ms | 566 ms | 566 ms | median | 38 |
| <a id="wall-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 83 ms | 83 ms | 83 ms | median | 38 |

<a id="t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 35, slots = 7, circuits = deep, streams = keccak, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>accept | 0.548 | 0.548 | 0.548 | mean | 73 |
| <a id="attempts-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts | 1.82 | 1.82 | 1.82 | mean | 40 |
| <a id="attempts-used-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>attempts-used | 1.82 | 1.82 | 1.82 | mean | 40 |
| <a id="bodies-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bodies | 3.45 | 3.45 | 3.45 | mean | 40 |
| <a id="bytes-attempt-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-attempt | 11.4 kB | 11.4 kB | 11.4 kB | mean | 70 |
| <a id="bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-later | 24.2 kB | 24.2 kB | 24.2 kB | mean | 40 |
| <a id="bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-offline | 20 kB | 20 kB | 20 kB | mean | 40 |
| <a id="bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>bytes-online | 4.24 kB | 4.24 kB | 4.24 kB | mean | 40 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-later | 1.89 MB | 1.89 MB | 1.89 MB | mean | 40 |
| <a id="coordinator-bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 1.89 MB | 1.89 MB | 1.89 MB | mean | 40 |
| <a id="coordinator-bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-online | 4.11 kB | 4.11 kB | 4.11 kB | mean | 40 |
| <a id="cpu-coordinator-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator | 23.7 ms | 23.7 ms | 23.7 ms | median | 40 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 16.7 ms | 16.7 ms | 16.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 7.37 ms | 7.37 ms | 7.37 ms | median | 40 |
| <a id="cpu-coordinator-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-online | 16.4 ms | 16.4 ms | 16.4 ms | median | 40 |
| <a id="cpu-party-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party | 5.02 s | 5.02 s | 5.02 s | median | 40 |
| <a id="cpu-party-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-keygen | 4.12 s | 4.12 s | 4.12 s | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean | 4.73 s | 4.73 s | 4.73 s | median | 40 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 4.01 s | 4.01 s | 4.01 s | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 4.28 s | 4.28 s | 4.28 s | median | 40 |
| <a id="cpu-party-mean-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-online | 646 ms | 646 ms | 646 ms | median | 40 |
| <a id="cpu-party-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-offline | 4.63 s | 4.63 s | 4.63 s | median | 40 |
| <a id="cpu-party-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-online | 647 ms | 647 ms | 647 ms | median | 40 |
| <a id="format-rate-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>format-rate | 0.952 | 0.952 | 0.952 | mean | 42 |
| <a id="in-bytes-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-later | 99.7 kB | 99.7 kB | 99.7 kB | mean | 40 |
| <a id="in-bytes-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-offline | 99.4 kB | 99.4 kB | 99.4 kB | mean | 40 |
| <a id="in-bytes-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-online | 316 B | 316 B | 316 B | mean | 40 |
| <a id="kits-used-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>kits-used | 6.6 | 6.6 | 6.6 | mean | 40 |
| <a id="lists-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 40 |
| <a id="rounds-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>rounds-online | 3.25 | 3.25 | 3.25 | mean | 40 |
| <a id="store-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>store-pool | 624 kB | 624 kB | 624 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>test-rate | 0.575 | 0.575 | 0.575 | mean | 73 |
| <a id="verify-bytes-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>verify-time | 99.1 µs | 99 µs | 99.2 µs | median | 1984 |
| <a id="wall-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall | 5.31 s | 5.31 s | 5.31 s | median | 40 |
| <a id="wall-keygen-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-keygen | 4.17 s | 4.17 s | 4.17 s | median | 1 |
| <a id="wall-offline-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-offline | 4.65 s | 4.65 s | 4.65 s | median | 40 |
| <a id="wall-online-t13-n19-f6-out0-audited1-width3-ahead3-length9-batch35-slots7-circuits-deep-streams-keccak-keygen-run"></a>wall-online | 666 ms | 666 ms | 666 ms | median | 40 |

<a id="t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 1, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 6, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>accept | 0.522 | 0.522 | 0.522 | mean | 69 |
| <a id="attempts-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.92 | 1.92 | 1.92 | mean | 36 |
| <a id="attempts-used-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.92 | 1.92 | 1.92 | mean | 36 |
| <a id="bodies-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.33 | 3.33 | 3.33 | mean | 36 |
| <a id="bytes-attempt-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 15.2 kB | 15.2 kB | 15.2 kB | mean | 72 |
| <a id="bytes-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 34.5 kB | 34.5 kB | 34.5 kB | mean | 36 |
| <a id="bytes-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 30.4 kB | 30.4 kB | 30.4 kB | mean | 36 |
| <a id="bytes-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.12 kB | 4.12 kB | 4.12 kB | mean | 36 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.14 MB | 2.14 MB | 2.14 MB | mean | 36 |
| <a id="coordinator-bytes-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.13 MB | 2.13 MB | 2.13 MB | mean | 36 |
| <a id="coordinator-bytes-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 4.11 kB | 4.11 kB | 4.11 kB | mean | 36 |
| <a id="cpu-coordinator-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 23.5 ms | 23.5 ms | 23.5 ms | median | 36 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 15.1 ms | 15.1 ms | 15.1 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 7.63 ms | 7.63 ms | 7.63 ms | median | 36 |
| <a id="cpu-coordinator-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.8 ms | 15.8 ms | 15.8 ms | median | 36 |
| <a id="cpu-party-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 1.32 s | 1.32 s | 1.32 s | median | 36 |
| <a id="cpu-party-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 964 ms | 964 ms | 964 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 1.27 s | 1.27 s | 1.27 s | median | 36 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 935 ms | 935 ms | 935 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 1.23 s | 1.23 s | 1.23 s | median | 36 |
| <a id="cpu-party-mean-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 67 ms | 67 ms | 67 ms | median | 36 |
| <a id="cpu-party-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 1.25 s | 1.25 s | 1.25 s | median | 36 |
| <a id="cpu-party-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 67.4 ms | 67.4 ms | 67.4 ms | median | 36 |
| <a id="format-rate-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.947 | 0.947 | 0.947 | mean | 38 |
| <a id="in-bytes-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 119 kB | 119 kB | 119 kB | mean | 36 |
| <a id="in-bytes-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 118 kB | 118 kB | 118 kB | mean | 36 |
| <a id="in-bytes-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 316 B | 316 B | 316 B | mean | 36 |
| <a id="kits-used-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.5 | 6.5 | 6.5 | mean | 36 |
| <a id="lists-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>lists | 1.06 | 1.06 | 1.06 | mean | 36 |
| <a id="rounds-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.22 | 3.22 | 3.22 | mean | 36 |
| <a id="store-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>store-pool | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.551 | 0.551 | 0.551 | mean | 69 |
| <a id="verify-bytes-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.5 µs | 99.4 µs | 99.9 µs | median | 1984 |
| <a id="wall-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall | 1.4 s | 1.4 s | 1.4 s | median | 36 |
| <a id="wall-keygen-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 991 ms | 991 ms | 991 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 1.32 s | 1.32 s | 1.32 s | median | 36 |
| <a id="wall-online-t13-n19-f6-out1-audited1-width3-ahead3-length9-batch36-slots6-circuits-deep-streams-aes-keygen-run"></a>wall-online | 84.8 ms | 84.8 ms | 84.8 ms | median | 36 |

<a id="t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 13, n = 19, f = 6, out = 6, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.521 | 0.521 | 0.521 | mean | 71 |
| <a id="attempts-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.92 | 1.92 | 1.92 | mean | 37 |
| <a id="attempts-used-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.92 | 1.92 | 1.92 | mean | 37 |
| <a id="bodies-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.32 | 3.32 | 3.32 | mean | 37 |
| <a id="bytes-attempt-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 61.2 kB | 61.2 kB | 61.2 kB | mean | 72 |
| <a id="bytes-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 631 kB | 631 kB | 631 kB | mean | 1 |
| <a id="bytes-later-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 123 kB | 123 kB | 123 kB | mean | 37 |
| <a id="bytes-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 119 kB | 119 kB | 119 kB | mean | 37 |
| <a id="bytes-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.11 kB | 4.11 kB | 4.11 kB | mean | 37 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 12.2 MB | 12.2 MB | 12.2 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.5 MB | 1.5 MB | 1.5 MB | mean | 37 |
| <a id="coordinator-bytes-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.49 MB | 1.49 MB | 1.49 MB | mean | 37 |
| <a id="coordinator-bytes-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 4.09 kB | 4.09 kB | 4.09 kB | mean | 37 |
| <a id="cpu-coordinator-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 22.1 ms | 22.1 ms | 22.1 ms | median | 37 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 14.7 ms | 14.7 ms | 14.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 6.27 ms | 6.27 ms | 6.27 ms | median | 37 |
| <a id="cpu-coordinator-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.8 ms | 15.8 ms | 15.8 ms | median | 37 |
| <a id="cpu-party-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 1.21 s | 1.21 s | 1.21 s | median | 37 |
| <a id="cpu-party-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 964 ms | 964 ms | 964 ms | median | 1 |
| <a id="cpu-party-mean-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 1.2 s | 1.2 s | 1.2 s | median | 37 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 938 ms | 938 ms | 938 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 1.13 s | 1.13 s | 1.13 s | median | 37 |
| <a id="cpu-party-mean-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 66.5 ms | 66.5 ms | 66.5 ms | median | 37 |
| <a id="cpu-party-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 1.14 s | 1.14 s | 1.14 s | median | 37 |
| <a id="cpu-party-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 67 ms | 67 ms | 67 ms | median | 37 |
| <a id="format-rate-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.949 | 0.949 | 0.949 | mean | 39 |
| <a id="in-bytes-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 1 |
| <a id="in-bytes-later-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 115 kB | 115 kB | 115 kB | mean | 37 |
| <a id="in-bytes-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 115 kB | 115 kB | 115 kB | mean | 37 |
| <a id="in-bytes-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 315 B | 315 B | 315 B | mean | 37 |
| <a id="kits-used-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.49 | 6.49 | 6.49 | mean | 37 |
| <a id="lists-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 37 |
| <a id="rounds-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.22 | 3.22 | 3.22 | mean | 37 |
| <a id="store-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 1 |
| <a id="store-pool-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 389 kB | 389 kB | 389 kB | mean | 1 |
| <a id="test-rate-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.549 | 0.549 | 0.549 | mean | 71 |
| <a id="verify-bytes-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.4 µs | 99.7 µs | median | 1984 |
| <a id="wall-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 1.27 s | 1.27 s | 1.27 s | median | 37 |
| <a id="wall-keygen-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 988 ms | 988 ms | 988 ms | median | 1 |
| <a id="wall-offline-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 1.18 s | 1.18 s | 1.18 s | median | 37 |
| <a id="wall-online-t13-n19-f6-out6-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 83.9 ms | 83.9 ms | 83.9 ms | median | 37 |

<a id="t13-n19-f6-out0-batch35"></a>

## t = 13, n = 19, f = 6, out = 0, batch = 35

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-dead-batch-t13-n19-f6-out0-batch35"></a>bytes-dead-batch | 9.34 kB | 9.34 kB | 9.34 kB | mean | 1 |
| <a id="bytes-dispute-t13-n19-f6-out0-batch35"></a>bytes-dispute | 6.73 kB | 6.73 kB | 6.73 kB | mean | 1 |
| <a id="bytes-failed-run-t13-n19-f6-out0-batch35"></a>bytes-failed-run | 51.5 kB | 51.5 kB | 51.5 kB | mean | 1 |
| <a id="cpu-party-dead-batch-t13-n19-f6-out0-batch35"></a>cpu-party-dead-batch | 162 ms | 162 ms | 162 ms | median | 1 |
| <a id="cpu-party-dispute-t13-n19-f6-out0-batch35"></a>cpu-party-dispute | 1.09 s | 1.09 s | 1.09 s | median | 1 |
| <a id="cpu-party-failed-run-t13-n19-f6-out0-batch35"></a>cpu-party-failed-run | 34.6 s | 34.6 s | 34.6 s | median | 1 |
| <a id="in-bytes-dead-batch-t13-n19-f6-out0-batch35"></a>in-bytes-dead-batch | 14 kB | 14 kB | 14 kB | mean | 1 |
| <a id="in-bytes-dispute-t13-n19-f6-out0-batch35"></a>in-bytes-dispute | 61.8 kB | 61.8 kB | 61.8 kB | mean | 1 |
| <a id="in-bytes-failed-run-t13-n19-f6-out0-batch35"></a>in-bytes-failed-run | 125 kB | 125 kB | 125 kB | mean | 1 |
| <a id="rounds-dead-batch-t13-n19-f6-out0-batch35"></a>rounds-dead-batch | 7 | 7 | 7 | mean | 1 |
| <a id="rounds-dispute-t13-n19-f6-out0-batch35"></a>rounds-dispute | 2 | 2 | 2 | mean | 1 |
| <a id="rounds-failed-run-t13-n19-f6-out0-batch35"></a>rounds-failed-run | 2 | 2 | 2 | mean | 1 |

<a id="t17-n25-f8-out0-audited1-width3-ahead0-length3-batch4-slots9-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, out = 0, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 9, circuits = short, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-out0-audited1-width3-ahead0-length3-batch4-slots9-circuits-short-streams-aes-keygen-run"></a>bytes-first | 93.1 kB | 93.1 kB | 93.1 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-out0-audited1-width3-ahead0-length3-batch4-slots9-circuits-short-streams-aes-keygen-run"></a>wall-first | 75.9 s | 75.9 s | 75.9 s | median | 1 |

<a id="t17-n25-f8-out8-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, out = 8, audited = 1, width = 3, ahead = 0, length = 3, batch = 4, slots = 1, circuits = short, streams = aes, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-out8-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 349 kB | 349 kB | 349 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-out8-audited1-width3-ahead0-length3-batch4-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 264 s | 264 s | 264 s | median | 1 |

<a id="t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>accept | 0.631 | 0.631 | 0.631 | mean | 103 |
| <a id="attempts-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.58 | 1.58 | 1.58 | mean | 65 |
| <a id="attempts-used-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.58 | 1.58 | 1.58 | mean | 65 |
| <a id="bodies-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.18 | 3.18 | 3.18 | mean | 65 |
| <a id="bytes-attempt-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 10.2 kB | 10.2 kB | 10.2 kB | mean | 108 |
| <a id="bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 21.2 kB | 21.2 kB | 21.2 kB | mean | 65 |
| <a id="bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 17 kB | 17 kB | 17 kB | mean | 65 |
| <a id="bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.18 kB | 4.18 kB | 4.18 kB | mean | 65 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.37 MB | 2.37 MB | 2.37 MB | mean | 65 |
| <a id="coordinator-bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.37 MB | 2.37 MB | 2.37 MB | mean | 65 |
| <a id="coordinator-bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 5.18 kB | 5.18 kB | 5.18 kB | mean | 65 |
| <a id="cpu-coordinator-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 25 ms | 25 ms | 25 ms | median | 65 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 650 ms | 650 ms | 650 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 9.59 ms | 9.59 ms | 9.59 ms | median | 65 |
| <a id="cpu-coordinator-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 15.4 ms | 15.4 ms | 15.4 ms | median | 65 |
| <a id="cpu-party-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 20.6 s | 20.6 s | 20.6 s | median | 65 |
| <a id="cpu-party-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 48.7 s | 48.7 s | 48.7 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 19.8 s | 19.8 s | 19.8 s | median | 65 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 46.4 s | 46.4 s | 46.4 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 18.5 s | 18.5 s | 18.5 s | median | 65 |
| <a id="cpu-party-mean-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 2.03 s | 2.03 s | 2.03 s | median | 65 |
| <a id="cpu-party-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 18.6 s | 18.6 s | 18.6 s | median | 65 |
| <a id="cpu-party-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 2.05 s | 2.05 s | 2.05 s | median | 65 |
| <a id="format-rate-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.985 | 0.985 | 0.985 | mean | 66 |
| <a id="in-bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95 kB | 95 kB | 95 kB | mean | 65 |
| <a id="in-bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 94.7 kB | 94.7 kB | 94.7 kB | mean | 65 |
| <a id="in-bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 305 B | 305 B | 305 B | mean | 65 |
| <a id="kits-used-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.23 | 6.23 | 6.23 | mean | 65 |
| <a id="lists-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 65 |
| <a id="rounds-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 3 |
| <a id="rounds-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.09 | 3.09 | 3.09 | mean | 65 |
| <a id="rounds-online-p90-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 65 |
| <a id="store-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store | 24.3 MB | 24.3 MB | 24.3 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store-pool | 641 kB | 641 kB | 641 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.641 | 0.641 | 0.641 | mean | 103 |
| <a id="verify-bytes-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.3 µs | 99.2 µs | 99.5 µs | median | 1984 |
| <a id="wall-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall | 20.9 s | 20.9 s | 20.9 s | median | 65 |
| <a id="wall-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 49.8 s | 49.8 s | 49.8 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 18.8 s | 18.8 s | 18.8 s | median | 65 |
| <a id="wall-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online | 2.11 s | 2.11 s | 2.11 s | median | 65 |
| <a id="wall-online-p90-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 2.06 s | 2.01 s | 4.19 s | p90 | 65 |

<a id="t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>

## t = 17, n = 25, f = 8, out = 0, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 9, circuits = deep, streams = keccak, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>accept | 0.556 | 0.556 | 0.556 | mean | 72 |
| <a id="attempts-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>attempts | 1.8 | 1.8 | 1.8 | mean | 40 |
| <a id="attempts-used-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>attempts-used | 1.8 | 1.8 | 1.8 | mean | 40 |
| <a id="bodies-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bodies | 3.15 | 3.15 | 3.15 | mean | 40 |
| <a id="bytes-attempt-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-attempt | 10.3 kB | 10.3 kB | 10.3 kB | mean | 72 |
| <a id="bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-later | 22.6 kB | 22.6 kB | 22.6 kB | mean | 40 |
| <a id="bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-offline | 18.5 kB | 18.5 kB | 18.5 kB | mean | 40 |
| <a id="bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>bytes-online | 4.13 kB | 4.13 kB | 4.13 kB | mean | 40 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-later | 2.57 MB | 2.57 MB | 2.57 MB | mean | 40 |
| <a id="coordinator-bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 2.56 MB | 2.56 MB | 2.56 MB | mean | 40 |
| <a id="coordinator-bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>coordinator-bytes-online | 5.1 kB | 5.1 kB | 5.1 kB | mean | 40 |
| <a id="cpu-coordinator-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator | 26 ms | 26 ms | 26 ms | median | 40 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 633 ms | 633 ms | 633 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 10.8 ms | 10.8 ms | 10.8 ms | median | 40 |
| <a id="cpu-coordinator-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-coordinator-online | 15.3 ms | 15.3 ms | 15.3 ms | median | 40 |
| <a id="cpu-party-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party | 213 s | 213 s | 213 s | median | 40 |
| <a id="cpu-party-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-keygen | 186 s | 186 s | 186 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean | 197 s | 197 s | 197 s | median | 40 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 183 s | 183 s | 183 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 180 s | 180 s | 180 s | median | 40 |
| <a id="cpu-party-mean-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-mean-online | 25.3 s | 25.3 s | 25.3 s | median | 40 |
| <a id="cpu-party-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-offline | 192 s | 192 s | 192 s | median | 40 |
| <a id="cpu-party-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>cpu-party-online | 25.3 s | 25.3 s | 25.3 s | median | 40 |
| <a id="format-rate-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 40 |
| <a id="in-bytes-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-later | 103 kB | 103 kB | 103 kB | mean | 40 |
| <a id="in-bytes-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-offline | 103 kB | 103 kB | 103 kB | mean | 40 |
| <a id="in-bytes-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>in-bytes-online | 300 B | 300 B | 300 B | mean | 40 |
| <a id="kits-used-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>kits-used | 6.15 | 6.15 | 6.15 | mean | 40 |
| <a id="lists-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>lists | 1 | 1 | 1 | mean | 40 |
| <a id="rounds-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-offline | 70 | 70 | 70 | mean | 2 |
| <a id="rounds-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>rounds-online | 3.05 | 3.05 | 3.05 | mean | 40 |
| <a id="store-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>store | 24.3 MB | 24.3 MB | 24.3 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>store-pool | 637 kB | 637 kB | 637 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>test-rate | 0.556 | 0.556 | 0.556 | mean | 72 |
| <a id="verify-bytes-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall | 218 s | 218 s | 218 s | median | 40 |
| <a id="wall-keygen-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-keygen | 189 s | 189 s | 189 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-offline | 193 s | 193 s | 193 s | median | 40 |
| <a id="wall-online-t17-n25-f8-out0-audited1-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run"></a>wall-online | 25.5 s | 25.5 s | 25.5 s | median | 40 |

<a id="t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 8, out = 8, audited = 1, width = 3, ahead = 3, length = 9, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.5 | 0.5 | 0.5 | mean | 36 |
| <a id="attempts-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 2 | 2 | 2 | mean | 18 |
| <a id="attempts-used-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2 | 2 | 2 | mean | 18 |
| <a id="bodies-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bodies | 3.5 | 3.5 | 3.5 | mean | 18 |
| <a id="bytes-attempt-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-attempt | 61.2 kB | 61.2 kB | 61.2 kB | mean | 36 |
| <a id="bytes-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 127 kB | 127 kB | 127 kB | mean | 18 |
| <a id="bytes-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 122 kB | 122 kB | 122 kB | mean | 18 |
| <a id="bytes-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.51 kB | 4.51 kB | 4.51 kB | mean | 18 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 526 MB | 526 MB | 526 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.02 MB | 2.02 MB | 2.02 MB | mean | 18 |
| <a id="coordinator-bytes-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.01 MB | 2.01 MB | 2.01 MB | mean | 18 |
| <a id="coordinator-bytes-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 5.15 kB | 5.15 kB | 5.15 kB | mean | 18 |
| <a id="cpu-coordinator-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 24.8 ms | 24.8 ms | 24.8 ms | median | 18 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 649 ms | 649 ms | 649 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 8.59 ms | 8.59 ms | 8.59 ms | median | 18 |
| <a id="cpu-coordinator-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 16.2 ms | 16.2 ms | 16.2 ms | median | 18 |
| <a id="cpu-party-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 47.9 s | 47.9 s | 47.9 s | median | 18 |
| <a id="cpu-party-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 48.9 s | 48.9 s | 48.9 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 47.2 s | 47.2 s | 47.2 s | median | 18 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 46.3 s | 46.3 s | 46.3 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 45 s | 45 s | 45 s | median | 18 |
| <a id="cpu-party-mean-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 2.15 s | 2.15 s | 2.15 s | median | 18 |
| <a id="cpu-party-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 45.8 s | 45.8 s | 45.8 s | median | 18 |
| <a id="cpu-party-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 2.16 s | 2.16 s | 2.16 s | median | 18 |
| <a id="format-rate-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 18 |
| <a id="in-bytes-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 119 kB | 119 kB | 119 kB | mean | 18 |
| <a id="in-bytes-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 118 kB | 118 kB | 118 kB | mean | 18 |
| <a id="in-bytes-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 303 B | 303 B | 303 B | mean | 18 |
| <a id="kits-used-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 6.5 | 6.5 | 6.5 | mean | 18 |
| <a id="lists-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 18 |
| <a id="rounds-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 84 | 84 | 84 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 3.17 | 3.17 | 3.17 | mean | 18 |
| <a id="store-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 24.3 MB | 24.3 MB | 24.3 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store-pool | 389 kB | 389 kB | 389 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.5 | 0.5 | 0.5 | mean | 36 |
| <a id="verify-bytes-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.5 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 49 s | 49 s | 49 s | median | 18 |
| <a id="wall-keygen-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 50 s | 50 s | 50 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 46.7 s | 46.7 s | 46.7 s | median | 18 |
| <a id="wall-online-t17-n25-f8-out8-audited1-width3-ahead3-length9-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 2.22 s | 2.22 s | 2.22 s | median | 18 |
