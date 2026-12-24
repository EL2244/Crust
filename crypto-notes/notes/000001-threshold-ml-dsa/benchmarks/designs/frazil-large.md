# Measured costs: Frazil for large groups

A run counts one batch of kits and the batches of attempts that it serves, with one set of signers. Bytes, rounds and times per signature vary with the row accept, and the tables scale them to a computed rate, the probability of passing the test times that of the format. A load is counted separately. A refused key counts toward the key that follows. See the [page](../../ideas/across/large-groups.md), [specification](../../specs/frazil-large.md), [frazil-large](../../code/frazil-large).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *kits*: kits of a batch; *batches*: batches of attempts in a run; *slots*: points at which a packed wire holds values; *circuits*: deep ones send less, short ones take fewer rounds; *absent*: holders that miss all batches, in the form that admits them.

Costs of this design: *bytes-load*: bytes sent for the load of the key; *in-bytes-load*: bytes received for it; *rounds-load*: its rounds; *coordinator-bytes-load*: bytes that all preparers receive for it; *cpu-party-load*: its work at the busiest party; *cpu-coordinator-load*: its work at the coordinator; *wall-load*: its path; *store-pool*: the most that a holder has after a batch (attempts, kits and, with absent holders, the load), counted as if packed (in memory it takes more); *bytes-attempt*: bytes sent for one attempt; *in-bytes-attempt*: bytes received for one attempt; *bytes-kit*: bytes sent for one kit; *in-bytes-kit*: bytes received for one kit; *rounds-kits*: rounds of a batch of kits; *rounds-attempts*: rounds of a batch of attempts with Commit.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh frazil-large 5-of-7 9-of-13` | measured, 8 | `c42998b35d5e` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 34-of-50 67-of-100 absent=0` | measured, 8 | `c42998b35d5e` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 absent=8` | measured, 8 | `c42998b35d5e` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 34-of-50 67-of-100` | measured, 8 | `c42998b35d5e` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 34-of-50 67-of-100 keys=three` | measured, 8 | `c42998b35d5e` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 34-of-50 67-of-100 chain=1` | measured, 8 | `c42998b35d5e` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh frazil-large 17-of-25 34-of-50 67-of-100 chain=3` | measured, 8 | `c42998b35d5e` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh frazil-large 34-of-50 67-of-100 absent=16` | measured, 8 | `c42998b35d5e` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 absent=33` | measured, 8 | `c42998b35d5e` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 absent=4` | measured, 8 | `c42998b35d5e` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 firsts=0 attempts=136 kits=544` | measured, 8 | `c42998b35d5e` |
| <a id="run-12"></a>12 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 firsts=0 attempts=17 kits=136` | measured, 8 | `c42998b35d5e` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 firsts=0 attempts=34 kits=136` | measured, 8 | `c42998b35d5e` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh frazil-large 67-of-100 firsts=0 attempts=8 kits=68` | measured, 8 | `c42998b35d5e` |

<a id="t5-n7-f2-batch3-kits4-batches1-slots2-chain0-keys2-circuits-short-keygen-run"></a>

## t = 5, n = 7, f = 2, batch = 3, kits = 4, batches = 1, slots = 2, chain = 0, keys = 2, circuits = short, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-batch3-kits4-batches1-slots2-chain0-keys2-circuits-short-keygen-run"></a>bytes-first | 722 kB | 721 kB | 722 kB | mean | 4 |
| <a id="wall-first-t5-n7-f2-batch3-kits4-batches1-slots2-chain0-keys2-circuits-short-keygen-run"></a>wall-first | 611 ms | 608 ms | 613 ms | median | 4 |

<a id="t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 5, n = 7, f = 2, batch = 32, kits = 256, batches = 8, slots = 2, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.547 | 0.547 | 0.547 | mean | 256 |
| <a id="attempts-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="bodies-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="bytes-attempt-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 121 kB | 121 kB | 121 kB | mean | 256 |
| <a id="bytes-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 770 kB | 770 kB | 770 kB | mean | 1 |
| <a id="bytes-kit-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 2.02 kB | 2.02 kB | 2.02 kB | mean | 256 |
| <a id="bytes-later-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 225 kB | 225 kB | 225 kB | mean | 140 |
| <a id="bytes-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 225 kB | 225 kB | 225 kB | mean | 140 |
| <a id="bytes-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 4.3 kB | 4.3 kB | 4.3 kB | mean | 140 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 5.48 MB | 5.48 MB | 5.48 MB | mean | 1 |
| <a id="coordinator-bytes-later-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 1.37 MB | 1.37 MB | 1.37 MB | mean | 140 |
| <a id="coordinator-bytes-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 1.37 MB | 1.37 MB | 1.37 MB | mean | 140 |
| <a id="coordinator-bytes-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 1.65 kB | 1.65 kB | 1.65 kB | mean | 140 |
| <a id="cpu-coordinator-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 16.8 ms | 16.8 ms | 16.8 ms | median | 140 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 34.9 ms | 34.9 ms | 34.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 11.4 ms | 11.4 ms | 11.4 ms | median | 140 |
| <a id="cpu-coordinator-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5.36 ms | 5.36 ms | 5.36 ms | median | 140 |
| <a id="cpu-party-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 155 ms | 155 ms | 155 ms | median | 140 |
| <a id="cpu-party-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 3.43 s | 3.43 s | 3.43 s | median | 1 |
| <a id="cpu-party-mean-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 153 ms | 153 ms | 153 ms | median | 140 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 3.38 s | 3.38 s | 3.38 s | median | 1 |
| <a id="cpu-party-mean-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 150 ms | 150 ms | 150 ms | median | 140 |
| <a id="cpu-party-mean-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.74 ms | 4.74 ms | 4.74 ms | median | 140 |
| <a id="cpu-party-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 151 ms | 151 ms | 151 ms | median | 140 |
| <a id="cpu-party-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 4.84 ms | 4.84 ms | 4.84 ms | median | 140 |
| <a id="format-rate-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.972 | 0.972 | 0.972 | mean | 144 |
| <a id="in-bytes-attempt-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 105 kB | 105 kB | 105 kB | mean | 256 |
| <a id="in-bytes-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 786 kB | 786 kB | 786 kB | mean | 1 |
| <a id="in-bytes-kit-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 2.66 kB | 2.66 kB | 2.66 kB | mean | 256 |
| <a id="in-bytes-later-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 198 kB | 198 kB | 198 kB | mean | 140 |
| <a id="in-bytes-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 198 kB | 198 kB | 198 kB | mean | 140 |
| <a id="in-bytes-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 446 B | 446 B | 446 B | mean | 140 |
| <a id="kits-used-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="rounds-attempts-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 8 |
| <a id="rounds-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.49 | 5.49 | 5.49 | mean | 140 |
| <a id="rounds-online-p90-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 30 | p90 | 140 |
| <a id="store-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>store | 64.8 kB | 64.8 kB | 64.8 kB | mean | 1 |
| <a id="store-pool-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 253 kB | 253 kB | 253 kB | mean | 1 |
| <a id="test-rate-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.562 | 0.562 | 0.562 | mean | 256 |
| <a id="verify-bytes-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 99.9 µs | 99.6 µs | 101 µs | median | 1984 |
| <a id="wall-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>wall | 176 ms | 176 ms | 176 ms | median | 140 |
| <a id="wall-keygen-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 3.48 s | 3.48 s | 3.48 s | median | 1 |
| <a id="wall-offline-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 166 ms | 166 ms | 166 ms | median | 140 |
| <a id="wall-online-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 10.2 ms | 10.2 ms | 10.2 ms | median | 140 |
| <a id="wall-online-p90-t5-n7-f2-batch32-kits256-batches8-slots2-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 20.6 ms | 5.27 ms | 61.1 ms | p90 | 140 |

<a id="t9-n13-f4-batch3-kits4-batches1-slots3-chain0-keys2-circuits-short-keygen-run"></a>

## t = 9, n = 13, f = 4, batch = 3, kits = 4, batches = 1, slots = 3, chain = 0, keys = 2, circuits = short, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-batch3-kits4-batches1-slots3-chain0-keys2-circuits-short-keygen-run"></a>bytes-first | 534 kB | 528 kB | 538 kB | mean | 4 |
| <a id="wall-first-t9-n13-f4-batch3-kits4-batches1-slots3-chain0-keys2-circuits-short-keygen-run"></a>wall-first | 560 ms | 557 ms | 565 ms | median | 4 |

<a id="t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 9, n = 13, f = 4, batch = 36, kits = 264, batches = 7, slots = 3, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.603 | 0.603 | 0.603 | mean | 252 |
| <a id="attempts-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.66 | 1.66 | 1.66 | mean | 152 |
| <a id="bodies-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.66 | 1.66 | 1.66 | mean | 152 |
| <a id="bytes-attempt-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 90.9 kB | 90.9 kB | 90.9 kB | mean | 252 |
| <a id="bytes-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 751 kB | 751 kB | 751 kB | mean | 1 |
| <a id="bytes-kit-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.71 kB | 1.71 kB | 1.71 kB | mean | 264 |
| <a id="bytes-later-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 158 kB | 158 kB | 158 kB | mean | 152 |
| <a id="bytes-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 154 kB | 154 kB | 154 kB | mean | 152 |
| <a id="bytes-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 4.43 kB | 4.43 kB | 4.43 kB | mean | 152 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 9.62 MB | 9.62 MB | 9.62 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 1.58 MB | 1.58 MB | 1.58 MB | mean | 152 |
| <a id="coordinator-bytes-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 1.57 MB | 1.57 MB | 1.57 MB | mean | 152 |
| <a id="coordinator-bytes-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 3.66 kB | 3.66 kB | 3.66 kB | mean | 152 |
| <a id="cpu-coordinator-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 20.7 ms | 20.7 ms | 20.7 ms | median | 152 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 55.5 ms | 55.5 ms | 55.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 16.4 ms | 16.4 ms | 16.4 ms | median | 152 |
| <a id="cpu-coordinator-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 4.32 ms | 4.32 ms | 4.32 ms | median | 152 |
| <a id="cpu-party-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 98.7 ms | 98.7 ms | 98.7 ms | median | 152 |
| <a id="cpu-party-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 3.17 s | 3.17 s | 3.17 s | median | 1 |
| <a id="cpu-party-mean-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 96.9 ms | 96.9 ms | 96.9 ms | median | 152 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 3.05 s | 3.05 s | 3.05 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 93.9 ms | 93.9 ms | 93.9 ms | median | 152 |
| <a id="cpu-party-mean-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.37 ms | 4.37 ms | 4.37 ms | median | 152 |
| <a id="cpu-party-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 94.4 ms | 94.4 ms | 94.4 ms | median | 152 |
| <a id="cpu-party-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 4.45 ms | 4.45 ms | 4.45 ms | median | 152 |
| <a id="format-rate-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 152 |
| <a id="in-bytes-attempt-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 72.5 kB | 72.5 kB | 72.5 kB | mean | 252 |
| <a id="in-bytes-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 744 kB | 744 kB | 744 kB | mean | 1 |
| <a id="in-bytes-kit-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 2.11 kB | 2.11 kB | 2.11 kB | mean | 264 |
| <a id="in-bytes-later-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 124 kB | 124 kB | 124 kB | mean | 152 |
| <a id="in-bytes-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 124 kB | 124 kB | 124 kB | mean | 152 |
| <a id="in-bytes-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 618 B | 618 B | 618 B | mean | 152 |
| <a id="kits-used-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.66 | 1.66 | 1.66 | mean | 152 |
| <a id="rounds-attempts-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 7 |
| <a id="rounds-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 4.97 | 4.97 | 4.97 | mean | 152 |
| <a id="rounds-online-p90-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 18 | p90 | 152 |
| <a id="store-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>store | 65 kB | 65 kB | 65 kB | mean | 1 |
| <a id="store-pool-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 284 kB | 284 kB | 284 kB | mean | 1 |
| <a id="test-rate-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.603 | 0.603 | 0.603 | mean | 252 |
| <a id="verify-bytes-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 99.7 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>wall | 122 ms | 122 ms | 122 ms | median | 152 |
| <a id="wall-keygen-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 3.24 s | 3.24 s | 3.24 s | median | 1 |
| <a id="wall-offline-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 113 ms | 113 ms | 113 ms | median | 152 |
| <a id="wall-online-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 9.06 ms | 9.06 ms | 9.06 ms | median | 152 |
| <a id="wall-online-p90-t9-n13-f4-batch36-kits264-batches7-slots3-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 16.8 ms | 5.33 ms | 42.3 ms | p90 | 152 |

<a id="t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run-absent0"></a>

## t = 17, n = 25, f = 8, batch = 3, kits = 4, batches = 1, slots = 5, chain = 0, keys = 2, circuits = short, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run-absent0"></a>bytes-first | 664 kB | 662 kB | 666 kB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run-absent0"></a>wall-first | 695 ms | 693 ms | 699 ms | median | 4 |

<a id="t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>

## t = 17, n = 25, f = 8, batch = 40, kits = 260, batches = 6, slots = 5, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>accept | 0.583 | 0.583 | 0.583 | mean | 240 |
| <a id="attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="bodies-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bodies | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-attempt | 59.4 kB | 59.4 kB | 59.4 kB | mean | 240 |
| <a id="bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-keygen | 798 kB | 798 kB | 798 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-kit | 1.55 kB | 1.55 kB | 1.55 kB | mean | 260 |
| <a id="bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-later | 108 kB | 108 kB | 108 kB | mean | 140 |
| <a id="bytes-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-load | 94.3 kB | 94.3 kB | 94.3 kB | mean | 1 |
| <a id="bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-offline | 105 kB | 105 kB | 105 kB | mean | 140 |
| <a id="bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-online | 3.61 kB | 3.61 kB | 3.61 kB | mean | 140 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-keygen | 19.8 MB | 19.8 MB | 19.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-later | 2.02 MB | 2.02 MB | 2.02 MB | mean | 140 |
| <a id="coordinator-bytes-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-load | 2.18 MB | 2.18 MB | 2.18 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-offline | 2 MB | 2 MB | 2 MB | mean | 140 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-online | 20 kB | 20 kB | 20 kB | mean | 140 |
| <a id="cpu-coordinator-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator | 26.9 ms | 26.9 ms | 26.9 ms | median | 140 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-keygen | 153 ms | 153 ms | 153 ms | median | 1 |
| <a id="cpu-coordinator-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-load | 21.6 ms | 21.6 ms | 21.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-offline | 22.4 ms | 22.4 ms | 22.4 ms | median | 140 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-online | 4.47 ms | 4.47 ms | 4.47 ms | median | 140 |
| <a id="cpu-party-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party | 65.8 ms | 65.8 ms | 65.8 ms | median | 140 |
| <a id="cpu-party-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-keygen | 2.69 s | 2.69 s | 2.69 s | median | 1 |
| <a id="cpu-party-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-load | 14.4 ms | 14.4 ms | 14.4 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean | 63.9 ms | 63.9 ms | 63.9 ms | median | 140 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-keygen | 2.57 s | 2.57 s | 2.57 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-offline | 60.9 ms | 60.9 ms | 60.9 ms | median | 140 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-online | 4.44 ms | 4.44 ms | 4.44 ms | median | 140 |
| <a id="cpu-party-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-offline | 61.5 ms | 61.5 ms | 61.5 ms | median | 140 |
| <a id="cpu-party-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-online | 4.59 ms | 4.59 ms | 4.59 ms | median | 140 |
| <a id="format-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>format-rate | 0.972 | 0.972 | 0.972 | mean | 144 |
| <a id="in-bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-attempt | 45.8 kB | 45.8 kB | 45.8 kB | mean | 240 |
| <a id="in-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-keygen | 801 kB | 801 kB | 801 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-kit | 1.94 kB | 1.94 kB | 1.94 kB | mean | 260 |
| <a id="in-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-later | 83.3 kB | 83.3 kB | 83.3 kB | mean | 140 |
| <a id="in-bytes-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-load | 88.5 kB | 88.5 kB | 88.5 kB | mean | 1 |
| <a id="in-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-offline | 82.1 kB | 82.1 kB | 82.1 kB | mean | 140 |
| <a id="in-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-online | 1.18 kB | 1.18 kB | 1.18 kB | mean | 140 |
| <a id="kits-used-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>kits-used | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="rounds-attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-attempts | 76 | 76 | 76 | mean | 6 |
| <a id="rounds-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-load | 14 | 14 | 14 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online | 5.14 | 5.14 | 5.14 | mean | 140 |
| <a id="rounds-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online-p90 | 9 | 3 | 15 | p90 | 140 |
| <a id="store-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store | 29.5 kB | 29.5 kB | 29.5 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store-pool | 334 kB | 334 kB | 334 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>test-rate | 0.6 | 0.6 | 0.6 | mean | 240 |
| <a id="verify-bytes-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-time | 99.3 µs | 99.2 µs | 99.4 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall | 97.4 ms | 97.4 ms | 97.4 ms | median | 140 |
| <a id="wall-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-keygen | 2.88 s | 2.88 s | 2.88 s | median | 1 |
| <a id="wall-load-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-load | 36.6 ms | 36.6 ms | 36.6 ms | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-offline | 87.8 ms | 87.8 ms | 87.8 ms | median | 140 |
| <a id="wall-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online | 9.57 ms | 9.57 ms | 9.57 ms | median | 140 |
| <a id="wall-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online-p90 | 18.7 ms | 5.6 ms | 48.7 ms | p90 | 140 |

<a id="t17-n25-f8-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent8"></a>

## t = 17, n = 25, f = 8, batch = 3, kits = 4, batches = 1, slots = 1, chain = 0, keys = 2, circuits = short, keygen = run, absent = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent8"></a>bytes-first | 1.25 MB | 1.25 MB | 1.25 MB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent8"></a>wall-first | 1.04 s | 1.03 s | 1.06 s | median | 4 |

<a id="t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>

## t = 17, n = 25, f = 8, batch = 32, kits = 256, batches = 8, slots = 1, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>accept | 0.547 | 0.547 | 0.547 | mean | 256 |
| <a id="attempts-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>attempts | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="bodies-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bodies | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="bytes-attempt-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-attempt | 206 kB | 206 kB | 206 kB | mean | 256 |
| <a id="bytes-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-keygen | 798 kB | 798 kB | 798 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-kit | 3.33 kB | 3.33 kB | 3.33 kB | mean | 256 |
| <a id="bytes-later-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-later | 392 kB | 392 kB | 392 kB | mean | 140 |
| <a id="bytes-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-load | 89.1 kB | 89.1 kB | 89.1 kB | mean | 1 |
| <a id="bytes-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-offline | 383 kB | 383 kB | 383 kB | mean | 140 |
| <a id="bytes-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>bytes-online | 8.89 kB | 8.89 kB | 8.89 kB | mean | 140 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>coordinator-bytes-keygen | 19.8 MB | 19.8 MB | 19.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>coordinator-bytes-later | 5.14 MB | 5.14 MB | 5.14 MB | mean | 140 |
| <a id="coordinator-bytes-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>coordinator-bytes-load | 996 kB | 996 kB | 996 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>coordinator-bytes-offline | 5.12 MB | 5.12 MB | 5.12 MB | mean | 140 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>coordinator-bytes-online | 21.4 kB | 21.4 kB | 21.4 kB | mean | 140 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-coordinator | 76.3 ms | 76.3 ms | 76.3 ms | median | 140 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-coordinator-keygen | 155 ms | 155 ms | 155 ms | median | 1 |
| <a id="cpu-coordinator-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-coordinator-load | 12.6 ms | 12.6 ms | 12.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-coordinator-offline | 71.4 ms | 71.4 ms | 71.4 ms | median | 140 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-coordinator-online | 4.93 ms | 4.93 ms | 4.93 ms | median | 140 |
| <a id="cpu-party-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party | 313 ms | 313 ms | 313 ms | median | 140 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-keygen | 2.66 s | 2.66 s | 2.66 s | median | 1 |
| <a id="cpu-party-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-load | 11.3 ms | 11.3 ms | 11.3 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-mean | 309 ms | 309 ms | 309 ms | median | 140 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-mean-keygen | 2.59 s | 2.59 s | 2.59 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-mean-offline | 304 ms | 304 ms | 304 ms | median | 140 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-mean-online | 5.28 ms | 5.28 ms | 5.28 ms | median | 140 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-offline | 308 ms | 308 ms | 308 ms | median | 140 |
| <a id="cpu-party-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>cpu-party-online | 5.54 ms | 5.54 ms | 5.54 ms | median | 140 |
| <a id="format-rate-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>format-rate | 0.933 | 0.933 | 0.933 | mean | 150 |
| <a id="in-bytes-attempt-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-attempt | 165 kB | 165 kB | 165 kB | mean | 256 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-keygen | 801 kB | 801 kB | 801 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-kit | 3.86 kB | 3.86 kB | 3.86 kB | mean | 256 |
| <a id="in-bytes-later-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-later | 311 kB | 311 kB | 311 kB | mean | 140 |
| <a id="in-bytes-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-load | 59.9 kB | 59.9 kB | 59.9 kB | mean | 1 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-offline | 309 kB | 309 kB | 309 kB | mean | 140 |
| <a id="in-bytes-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>in-bytes-online | 1.26 kB | 1.26 kB | 1.26 kB | mean | 140 |
| <a id="kits-used-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>kits-used | 1.83 | 1.83 | 1.83 | mean | 140 |
| <a id="rounds-attempts-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-attempts | 77 | 77 | 77 | mean | 8 |
| <a id="rounds-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-kits | 25 | 25 | 25 | mean | 1 |
| <a id="rounds-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-load | 13 | 13 | 13 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-online | 5.49 | 5.49 | 5.49 | mean | 140 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 140 |
| <a id="store-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>store | 29.5 kB | 29.5 kB | 29.5 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>store-pool | 378 kB | 378 kB | 378 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>test-rate | 0.586 | 0.586 | 0.586 | mean | 256 |
| <a id="verify-bytes-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>verify-time | 99.9 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall | 399 ms | 399 ms | 399 ms | median | 140 |
| <a id="wall-keygen-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall-keygen | 2.85 s | 2.85 s | 2.85 s | median | 1 |
| <a id="wall-load-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall-load | 24.1 ms | 24.1 ms | 24.1 ms | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall-offline | 387 ms | 387 ms | 387 ms | median | 140 |
| <a id="wall-online-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall-online | 11.5 ms | 11.5 ms | 11.5 ms | median | 140 |
| <a id="wall-online-p90-t17-n25-f8-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent8"></a>wall-online-p90 | 22.3 ms | 6.75 ms | 38.8 ms | p90 | 140 |

<a id="t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 3, kits = 4, batches = 1, slots = 5, chain = 0, keys = 2, circuits = short, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run"></a>bytes-first | 669 kB | 570 kB | 963 kB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys2-circuits-short-keygen-run"></a>wall-first | 671 ms | 666 ms | 794 ms | median | 4 |

<a id="t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys3-circuits-short-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 3, kits = 4, batches = 1, slots = 5, chain = 0, keys = 3, circuits = short, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys3-circuits-short-keygen-run"></a>bytes-first | 490 kB | 488 kB | 491 kB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch3-kits4-batches1-slots5-chain0-keys3-circuits-short-keygen-run"></a>wall-first | 705 ms | 702 ms | 707 ms | median | 4 |

<a id="t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 40, kits = 260, batches = 3, slots = 5, chain = 1, keys = 2, circuits = deep, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>accept | 0.625 | 0.625 | 0.625 | mean | 120 |
| <a id="attempts-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>attempts | 1.6 | 1.6 | 1.6 | mean | 75 |
| <a id="bodies-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bodies | 1.6 | 1.6 | 1.6 | mean | 75 |
| <a id="bytes-attempt-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 59.4 kB | 59.4 kB | 59.4 kB | mean | 120 |
| <a id="bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 724 kB | 724 kB | 724 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.55 kB | 1.55 kB | 1.55 kB | mean | 260 |
| <a id="bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-later | 105 kB | 105 kB | 105 kB | mean | 75 |
| <a id="bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-offline | 100 kB | 100 kB | 100 kB | mean | 75 |
| <a id="bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>bytes-online | 4.35 kB | 4.35 kB | 4.35 kB | mean | 75 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 18.7 MB | 18.7 MB | 18.7 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 1.96 MB | 1.96 MB | 1.96 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 1.95 MB | 1.95 MB | 1.95 MB | mean | 75 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 18.5 kB | 18.5 kB | 18.5 kB | mean | 75 |
| <a id="cpu-coordinator-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 29.3 ms | 29.3 ms | 29.3 ms | median | 75 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 138 ms | 138 ms | 138 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 21.3 ms | 21.3 ms | 21.3 ms | median | 75 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 8.04 ms | 8.04 ms | 8.04 ms | median | 75 |
| <a id="cpu-party-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party | 69.5 ms | 69.5 ms | 69.5 ms | median | 75 |
| <a id="cpu-party-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.62 s | 2.62 s | 2.62 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 66.1 ms | 66.1 ms | 66.1 ms | median | 75 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.55 s | 2.55 s | 2.55 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 60.8 ms | 60.8 ms | 60.8 ms | median | 75 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 7.78 ms | 7.78 ms | 7.78 ms | median | 75 |
| <a id="cpu-party-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 61.8 ms | 61.8 ms | 61.8 ms | median | 75 |
| <a id="cpu-party-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 7.83 ms | 7.83 ms | 7.83 ms | median | 75 |
| <a id="format-rate-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 75 |
| <a id="in-bytes-attempt-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 45.8 kB | 45.8 kB | 45.8 kB | mean | 120 |
| <a id="in-bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.94 kB | 1.94 kB | 1.94 kB | mean | 260 |
| <a id="in-bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 80.9 kB | 80.9 kB | 80.9 kB | mean | 75 |
| <a id="in-bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 80 kB | 80 kB | 80 kB | mean | 75 |
| <a id="in-bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 1.86 kB | 1.86 kB | 1.86 kB | mean | 75 |
| <a id="kits-used-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>kits-used | 3.15 | 3.15 | 3.15 | mean | 75 |
| <a id="rounds-attempts-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 3 |
| <a id="rounds-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online | 3.76 | 3.76 | 3.76 | mean | 75 |
| <a id="rounds-online-p90-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 5 | 3 | 9 | p90 | 75 |
| <a id="store-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>store | 65.4 kB | 65.4 kB | 65.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>store-pool | 280 kB | 280 kB | 280 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>test-rate | 0.625 | 0.625 | 0.625 | mean | 120 |
| <a id="verify-bytes-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>verify-time | 99.8 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>wall | 101 ms | 101 ms | 101 ms | median | 75 |
| <a id="wall-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.78 s | 2.78 s | 2.78 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>wall-offline | 85.1 ms | 85.1 ms | 85.1 ms | median | 75 |
| <a id="wall-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>wall-online | 16 ms | 16 ms | 16 ms | median | 75 |
| <a id="wall-online-p90-t17-n25-f8-batch40-kits260-batches3-slots5-chain1-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 15.8 ms | 15.1 ms | 30.9 ms | p90 | 75 |

<a id="t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 40, kits = 260, batches = 3, slots = 5, chain = 3, keys = 2, circuits = deep, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>accept | 0.625 | 0.625 | 0.625 | mean | 120 |
| <a id="attempts-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>attempts | 1.6 | 1.6 | 1.6 | mean | 75 |
| <a id="bodies-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bodies | 3.15 | 3.15 | 3.15 | mean | 75 |
| <a id="bytes-attempt-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 59.4 kB | 59.4 kB | 59.4 kB | mean | 120 |
| <a id="bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 724 kB | 724 kB | 724 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.55 kB | 1.55 kB | 1.55 kB | mean | 260 |
| <a id="bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-later | 108 kB | 108 kB | 108 kB | mean | 75 |
| <a id="bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-offline | 100 kB | 100 kB | 100 kB | mean | 75 |
| <a id="bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>bytes-online | 7.45 kB | 7.45 kB | 7.45 kB | mean | 75 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 18.7 MB | 18.7 MB | 18.7 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 1.96 MB | 1.96 MB | 1.96 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 1.95 MB | 1.95 MB | 1.95 MB | mean | 75 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 18.3 kB | 18.3 kB | 18.3 kB | mean | 75 |
| <a id="cpu-coordinator-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 30.2 ms | 30.2 ms | 30.2 ms | median | 75 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 141 ms | 141 ms | 141 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 22 ms | 22 ms | 22 ms | median | 75 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 8.16 ms | 8.16 ms | 8.16 ms | median | 75 |
| <a id="cpu-party-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party | 70.3 ms | 70.3 ms | 70.3 ms | median | 75 |
| <a id="cpu-party-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.7 s | 2.7 s | 2.7 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 66.7 ms | 66.7 ms | 66.7 ms | median | 75 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.58 s | 2.58 s | 2.58 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 61.3 ms | 61.3 ms | 61.3 ms | median | 75 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 8.07 ms | 8.07 ms | 8.07 ms | median | 75 |
| <a id="cpu-party-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 62.3 ms | 62.3 ms | 62.3 ms | median | 75 |
| <a id="cpu-party-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 8.13 ms | 8.13 ms | 8.13 ms | median | 75 |
| <a id="format-rate-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 75 |
| <a id="in-bytes-attempt-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 45.8 kB | 45.8 kB | 45.8 kB | mean | 120 |
| <a id="in-bytes-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.94 kB | 1.94 kB | 1.94 kB | mean | 260 |
| <a id="in-bytes-later-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 80.9 kB | 80.9 kB | 80.9 kB | mean | 75 |
| <a id="in-bytes-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 80 kB | 80 kB | 80 kB | mean | 75 |
| <a id="in-bytes-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 1.85 kB | 1.85 kB | 1.85 kB | mean | 75 |
| <a id="kits-used-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>kits-used | 3.15 | 3.15 | 3.15 | mean | 75 |
| <a id="rounds-attempts-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 3 |
| <a id="rounds-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online | 3.24 | 3.24 | 3.24 | mean | 75 |
| <a id="rounds-online-p90-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 75 |
| <a id="store-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>store | 65.4 kB | 65.4 kB | 65.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>store-pool | 280 kB | 280 kB | 280 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>test-rate | 0.625 | 0.625 | 0.625 | mean | 120 |
| <a id="verify-bytes-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>wall | 103 ms | 103 ms | 103 ms | median | 75 |
| <a id="wall-keygen-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.86 s | 2.86 s | 2.86 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>wall-offline | 86.6 ms | 86.6 ms | 86.6 ms | median | 75 |
| <a id="wall-online-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>wall-online | 16.4 ms | 16.4 ms | 16.4 ms | median | 75 |
| <a id="wall-online-p90-t17-n25-f8-batch40-kits260-batches3-slots5-chain3-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 16 ms | 15.5 ms | 31.3 ms | p90 | 75 |

<a id="t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 40, kits = 260, batches = 6, slots = 5, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.575 | 0.575 | 0.575 | mean | 240 |
| <a id="attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.74 | 1.74 | 1.74 | mean | 138 |
| <a id="bodies-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.74 | 1.74 | 1.74 | mean | 138 |
| <a id="bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 59.4 kB | 59.4 kB | 59.4 kB | mean | 240 |
| <a id="bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 725 kB | 725 kB | 725 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.55 kB | 1.55 kB | 1.55 kB | mean | 260 |
| <a id="bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 110 kB | 110 kB | 110 kB | mean | 138 |
| <a id="bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 106 kB | 106 kB | 106 kB | mean | 138 |
| <a id="bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 4.16 kB | 4.16 kB | 4.16 kB | mean | 138 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 18.7 MB | 18.7 MB | 18.7 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.04 MB | 2.04 MB | 2.04 MB | mean | 138 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2.03 MB | 2.03 MB | 2.03 MB | mean | 138 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 11.1 kB | 11.1 kB | 11.1 kB | mean | 138 |
| <a id="cpu-coordinator-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 28.1 ms | 28.1 ms | 28.1 ms | median | 138 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 141 ms | 141 ms | 141 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 23.4 ms | 23.4 ms | 23.4 ms | median | 138 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 4.65 ms | 4.65 ms | 4.65 ms | median | 138 |
| <a id="cpu-party-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 67.5 ms | 67.5 ms | 67.5 ms | median | 138 |
| <a id="cpu-party-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.64 s | 2.64 s | 2.64 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 65.2 ms | 65.2 ms | 65.2 ms | median | 138 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.59 s | 2.59 s | 2.59 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 62.1 ms | 62.1 ms | 62.1 ms | median | 138 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.59 ms | 4.59 ms | 4.59 ms | median | 138 |
| <a id="cpu-party-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 63.1 ms | 63.1 ms | 63.1 ms | median | 138 |
| <a id="cpu-party-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 4.74 ms | 4.74 ms | 4.74 ms | median | 138 |
| <a id="format-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.972 | 0.972 | 0.972 | mean | 142 |
| <a id="in-bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 45.8 kB | 45.8 kB | 45.8 kB | mean | 240 |
| <a id="in-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.94 kB | 1.94 kB | 1.94 kB | mean | 260 |
| <a id="in-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 83.5 kB | 83.5 kB | 83.5 kB | mean | 138 |
| <a id="in-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 83.3 kB | 83.3 kB | 83.3 kB | mean | 138 |
| <a id="in-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 1.1 kB | 1.1 kB | 1.1 kB | mean | 138 |
| <a id="kits-used-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.74 | 1.74 | 1.74 | mean | 138 |
| <a id="rounds-attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 6 |
| <a id="rounds-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.22 | 5.22 | 5.22 | mean | 138 |
| <a id="rounds-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 138 |
| <a id="store-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>store | 65.4 kB | 65.4 kB | 65.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 280 kB | 280 kB | 280 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.592 | 0.592 | 0.592 | mean | 240 |
| <a id="verify-bytes-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>wall | 98.8 ms | 98.8 ms | 98.8 ms | median | 138 |
| <a id="wall-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.79 s | 2.79 s | 2.79 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 88.4 ms | 88.4 ms | 88.4 ms | median | 138 |
| <a id="wall-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 10.4 ms | 10.4 ms | 10.4 ms | median | 138 |
| <a id="wall-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 16.9 ms | 5.5 ms | 43.9 ms | p90 | 138 |

<a id="t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 40, kits = 260, batches = 6, slots = 5, chain = 0, keys = 3, circuits = deep, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>accept | 0.583 | 0.583 | 0.583 | mean | 240 |
| <a id="attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="bodies-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bodies | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-attempt | 46.7 kB | 46.7 kB | 46.7 kB | mean | 240 |
| <a id="bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-keygen | 728 kB | 728 kB | 728 kB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-kit | 1.55 kB | 1.55 kB | 1.55 kB | mean | 260 |
| <a id="bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-later | 87 kB | 87 kB | 87 kB | mean | 140 |
| <a id="bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-offline | 82.9 kB | 82.9 kB | 82.9 kB | mean | 140 |
| <a id="bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>bytes-online | 4.1 kB | 4.1 kB | 4.1 kB | mean | 140 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 18.9 MB | 18.9 MB | 18.9 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.01 MB | 2.01 MB | 2.01 MB | mean | 140 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2 MB | 2 MB | 2 MB | mean | 140 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-online | 10.9 kB | 10.9 kB | 10.9 kB | mean | 140 |
| <a id="cpu-coordinator-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator | 35.7 ms | 35.7 ms | 35.7 ms | median | 140 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 140 ms | 140 ms | 140 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 31.1 ms | 31.1 ms | 31.1 ms | median | 140 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-online | 4.56 ms | 4.56 ms | 4.56 ms | median | 140 |
| <a id="cpu-party-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party | 69.3 ms | 69.3 ms | 69.3 ms | median | 140 |
| <a id="cpu-party-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.64 s | 2.64 s | 2.64 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean | 67.4 ms | 67.4 ms | 67.4 ms | median | 140 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.58 s | 2.58 s | 2.58 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 64.4 ms | 64.4 ms | 64.4 ms | median | 140 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.48 ms | 4.48 ms | 4.48 ms | median | 140 |
| <a id="cpu-party-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-offline | 65.4 ms | 65.4 ms | 65.4 ms | median | 140 |
| <a id="cpu-party-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-online | 4.72 ms | 4.72 ms | 4.72 ms | median | 140 |
| <a id="format-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>format-rate | 0.979 | 0.979 | 0.979 | mean | 143 |
| <a id="in-bytes-attempt-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-attempt | 45.8 kB | 45.8 kB | 45.8 kB | mean | 240 |
| <a id="in-bytes-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-keygen | 763 kB | 763 kB | 763 kB | mean | 1 |
| <a id="in-bytes-kit-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-kit | 1.94 kB | 1.94 kB | 1.94 kB | mean | 260 |
| <a id="in-bytes-later-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-later | 82.3 kB | 82.3 kB | 82.3 kB | mean | 140 |
| <a id="in-bytes-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-offline | 82.1 kB | 82.1 kB | 82.1 kB | mean | 140 |
| <a id="in-bytes-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-online | 1.08 kB | 1.08 kB | 1.08 kB | mean | 140 |
| <a id="kits-used-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>kits-used | 1.71 | 1.71 | 1.71 | mean | 140 |
| <a id="rounds-attempts-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 6 |
| <a id="rounds-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>rounds-keygen | 55 | 55 | 55 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online | 5.14 | 5.14 | 5.14 | mean | 140 |
| <a id="rounds-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 140 |
| <a id="store-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>store | 74.2 kB | 74.2 kB | 74.2 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>store-pool | 280 kB | 280 kB | 280 kB | mean | 1 |
| <a id="test-rate-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>test-rate | 0.596 | 0.596 | 0.596 | mean | 240 |
| <a id="verify-bytes-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>verify-time | 99.7 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>wall | 108 ms | 108 ms | 108 ms | median | 140 |
| <a id="wall-keygen-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>wall-keygen | 2.79 s | 2.79 s | 2.79 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>wall-offline | 98.2 ms | 98.2 ms | 98.2 ms | median | 140 |
| <a id="wall-online-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>wall-online | 10 ms | 10 ms | 10 ms | median | 140 |
| <a id="wall-online-p90-t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys3-circuits-deep-keygen-run"></a>wall-online-p90 | 20.8 ms | 5.44 ms | 36.2 ms | p90 | 140 |

<a id="t17-n25-f8-batch6-kits8-batches1-slots5-chain1-keys2-circuits-short-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 6, kits = 8, batches = 1, slots = 5, chain = 1, keys = 2, circuits = short, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch6-kits8-batches1-slots5-chain1-keys2-circuits-short-keygen-run"></a>bytes-first | 861 kB | 859 kB | 863 kB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch6-kits8-batches1-slots5-chain1-keys2-circuits-short-keygen-run"></a>wall-first | 801 ms | 798 ms | 806 ms | median | 4 |

<a id="t17-n25-f8-batch6-kits8-batches1-slots5-chain3-keys2-circuits-short-keygen-run"></a>

## t = 17, n = 25, f = 8, batch = 6, kits = 8, batches = 1, slots = 5, chain = 3, keys = 2, circuits = short, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch6-kits8-batches1-slots5-chain3-keys2-circuits-short-keygen-run"></a>bytes-first | 864 kB | 859 kB | 867 kB | mean | 4 |
| <a id="wall-first-t17-n25-f8-batch6-kits8-batches1-slots5-chain3-keys2-circuits-short-keygen-run"></a>wall-first | 805 ms | 800 ms | 811 ms | median | 4 |

<a id="t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent0"></a>

## t = 34, n = 50, f = 16, batch = 3, kits = 4, batches = 1, slots = 9, chain = 0, keys = 2, circuits = short, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent0"></a>bytes-first | 611 kB | 608 kB | 616 kB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent0"></a>wall-first | 1.1 s | 1.09 s | 1.11 s | median | 4 |

<a id="t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>

## t = 34, n = 50, f = 16, batch = 36, kits = 288, batches = 8, slots = 9, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>accept | 0.569 | 0.569 | 0.569 | mean | 288 |
| <a id="attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>attempts | 1.76 | 1.76 | 1.76 | mean | 164 |
| <a id="bodies-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bodies | 1.76 | 1.76 | 1.76 | mean | 164 |
| <a id="bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-attempt | 38.3 kB | 38.3 kB | 38.3 kB | mean | 288 |
| <a id="bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-keygen | 820 kB | 820 kB | 820 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-kit | 1.32 kB | 1.32 kB | 1.32 kB | mean | 288 |
| <a id="bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-later | 74.4 kB | 74.4 kB | 74.4 kB | mean | 164 |
| <a id="bytes-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-load | 108 kB | 108 kB | 108 kB | mean | 1 |
| <a id="bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-offline | 69.6 kB | 69.6 kB | 69.6 kB | mean | 164 |
| <a id="bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-online | 4.8 kB | 4.8 kB | 4.8 kB | mean | 164 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-keygen | 45.5 MB | 45.5 MB | 45.5 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-later | 2.78 MB | 2.78 MB | 2.78 MB | mean | 164 |
| <a id="coordinator-bytes-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-load | 5.96 MB | 5.96 MB | 5.96 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-offline | 2.7 MB | 2.7 MB | 2.7 MB | mean | 164 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-online | 71.8 kB | 71.8 kB | 71.8 kB | mean | 164 |
| <a id="cpu-coordinator-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator | 42.6 ms | 42.6 ms | 42.6 ms | median | 164 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-keygen | 368 ms | 368 ms | 368 ms | median | 1 |
| <a id="cpu-coordinator-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-load | 61.5 ms | 61.5 ms | 61.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-offline | 37.6 ms | 37.6 ms | 37.6 ms | median | 164 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-online | 5.02 ms | 5.02 ms | 5.02 ms | median | 164 |
| <a id="cpu-party-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party | 42.9 ms | 42.9 ms | 42.9 ms | median | 164 |
| <a id="cpu-party-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-keygen | 2.27 s | 2.27 s | 2.27 s | median | 1 |
| <a id="cpu-party-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-load | 25.1 ms | 25.1 ms | 25.1 ms | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean | 40.9 ms | 40.9 ms | 40.9 ms | median | 164 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-keygen | 2.2 s | 2.2 s | 2.2 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-offline | 37.6 ms | 37.6 ms | 37.6 ms | median | 164 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-online | 4.76 ms | 4.76 ms | 4.76 ms | median | 164 |
| <a id="cpu-party-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-offline | 38.1 ms | 38.1 ms | 38.1 ms | median | 164 |
| <a id="cpu-party-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-online | 4.98 ms | 4.98 ms | 4.98 ms | median | 164 |
| <a id="format-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>format-rate | 0.943 | 0.943 | 0.943 | mean | 174 |
| <a id="in-bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-attempt | 29.3 kB | 29.3 kB | 29.3 kB | mean | 288 |
| <a id="in-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-keygen | 916 kB | 916 kB | 916 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-kit | 1.87 kB | 1.87 kB | 1.87 kB | mean | 288 |
| <a id="in-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-later | 56.8 kB | 56.8 kB | 56.8 kB | mean | 164 |
| <a id="in-bytes-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-load | 120 kB | 120 kB | 120 kB | mean | 1 |
| <a id="in-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-offline | 54.7 kB | 54.7 kB | 54.7 kB | mean | 164 |
| <a id="in-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-online | 2.11 kB | 2.11 kB | 2.11 kB | mean | 164 |
| <a id="kits-used-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>kits-used | 1.76 | 1.76 | 1.76 | mean | 164 |
| <a id="rounds-attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-attempts | 76 | 76 | 76 | mean | 8 |
| <a id="rounds-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-load | 14 | 14 | 14 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online | 5.27 | 5.27 | 5.27 | mean | 164 |
| <a id="rounds-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online-p90 | 9 | 3 | 18 | p90 | 164 |
| <a id="store-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store | 30.3 kB | 30.3 kB | 30.3 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store-pool | 323 kB | 323 kB | 323 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>test-rate | 0.604 | 0.604 | 0.604 | mean | 288 |
| <a id="verify-bytes-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall | 88.9 ms | 88.9 ms | 88.9 ms | median | 164 |
| <a id="wall-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-keygen | 2.66 s | 2.66 s | 2.66 s | median | 1 |
| <a id="wall-load-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-load | 87.5 ms | 87.5 ms | 87.5 ms | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-offline | 78 ms | 78 ms | 78 ms | median | 164 |
| <a id="wall-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online | 10.9 ms | 10.9 ms | 10.9 ms | median | 164 |
| <a id="wall-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online-p90 | 21.6 ms | 6.7 ms | 66.2 ms | p90 | 164 |

<a id="t34-n50-f16-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent16"></a>

## t = 34, n = 50, f = 16, batch = 3, kits = 4, batches = 1, slots = 1, chain = 0, keys = 2, circuits = short, keygen = run, absent = 16

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent16"></a>bytes-first | 1.36 MB | 1.36 MB | 1.37 MB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent16"></a>wall-first | 1.4 s | 1.38 s | 1.42 s | median | 4 |

<a id="t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>

## t = 34, n = 50, f = 16, batch = 32, kits = 256, batches = 8, slots = 1, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 16

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>accept | 0.531 | 0.531 | 0.531 | mean | 256 |
| <a id="attempts-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>attempts | 1.88 | 1.88 | 1.88 | mean | 136 |
| <a id="bodies-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bodies | 1.88 | 1.88 | 1.88 | mean | 136 |
| <a id="bytes-attempt-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-attempt | 221 kB | 221 kB | 221 kB | mean | 256 |
| <a id="bytes-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-keygen | 820 kB | 820 kB | 820 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-kit | 3.62 kB | 3.62 kB | 3.62 kB | mean | 256 |
| <a id="bytes-later-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-later | 434 kB | 434 kB | 434 kB | mean | 136 |
| <a id="bytes-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-load | 99.8 kB | 99.8 kB | 99.8 kB | mean | 1 |
| <a id="bytes-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-offline | 423 kB | 423 kB | 423 kB | mean | 136 |
| <a id="bytes-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-online | 11.2 kB | 11.2 kB | 11.2 kB | mean | 136 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-keygen | 45.5 MB | 45.5 MB | 45.5 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-later | 10.8 MB | 10.8 MB | 10.8 MB | mean | 136 |
| <a id="coordinator-bytes-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-load | 2.38 MB | 2.38 MB | 2.38 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-offline | 10.7 MB | 10.7 MB | 10.7 MB | mean | 136 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-online | 76.9 kB | 76.9 kB | 76.9 kB | mean | 136 |
| <a id="cpu-coordinator-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator | 187 ms | 187 ms | 187 ms | median | 136 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-keygen | 411 ms | 411 ms | 411 ms | median | 1 |
| <a id="cpu-coordinator-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-load | 36.6 ms | 36.6 ms | 36.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-offline | 182 ms | 182 ms | 182 ms | median | 136 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-online | 5.6 ms | 5.6 ms | 5.6 ms | median | 136 |
| <a id="cpu-party-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party | 335 ms | 335 ms | 335 ms | median | 136 |
| <a id="cpu-party-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-keygen | 2.31 s | 2.31 s | 2.31 s | median | 1 |
| <a id="cpu-party-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-load | 14.5 ms | 14.5 ms | 14.5 ms | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean | 331 ms | 331 ms | 331 ms | median | 136 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-keygen | 2.24 s | 2.24 s | 2.24 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-offline | 326 ms | 326 ms | 326 ms | median | 136 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-online | 5.8 ms | 5.8 ms | 5.8 ms | median | 136 |
| <a id="cpu-party-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-offline | 329 ms | 329 ms | 329 ms | median | 136 |
| <a id="cpu-party-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-online | 6.21 ms | 6.21 ms | 6.21 ms | median | 136 |
| <a id="format-rate-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>format-rate | 0.965 | 0.965 | 0.965 | mean | 141 |
| <a id="in-bytes-attempt-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-attempt | 166 kB | 166 kB | 166 kB | mean | 256 |
| <a id="in-bytes-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-keygen | 916 kB | 916 kB | 916 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-kit | 4.01 kB | 4.01 kB | 4.01 kB | mean | 256 |
| <a id="in-bytes-later-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-later | 322 kB | 322 kB | 322 kB | mean | 136 |
| <a id="in-bytes-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-load | 70.8 kB | 70.8 kB | 70.8 kB | mean | 1 |
| <a id="in-bytes-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-offline | 320 kB | 320 kB | 320 kB | mean | 136 |
| <a id="in-bytes-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-online | 2.26 kB | 2.26 kB | 2.26 kB | mean | 136 |
| <a id="kits-used-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>kits-used | 1.88 | 1.88 | 1.88 | mean | 136 |
| <a id="rounds-attempts-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-attempts | 77 | 77 | 77 | mean | 8 |
| <a id="rounds-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-kits | 25 | 25 | 25 | mean | 1 |
| <a id="rounds-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-load | 13 | 13 | 13 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-online | 5.65 | 5.65 | 5.65 | mean | 136 |
| <a id="rounds-online-p90-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-online-p90 | 12 | 3 | 18 | p90 | 136 |
| <a id="store-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>store | 30.3 kB | 30.3 kB | 30.3 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>store-pool | 396 kB | 396 kB | 396 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>test-rate | 0.551 | 0.551 | 0.551 | mean | 256 |
| <a id="verify-bytes-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall | 534 ms | 534 ms | 534 ms | median | 136 |
| <a id="wall-keygen-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-keygen | 2.75 s | 2.75 s | 2.75 s | median | 1 |
| <a id="wall-load-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-load | 51.4 ms | 51.4 ms | 51.4 ms | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-offline | 519 ms | 519 ms | 519 ms | median | 136 |
| <a id="wall-online-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-online | 15 ms | 15 ms | 15 ms | median | 136 |
| <a id="wall-online-p90-t34-n50-f16-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-online-p90 | 30.4 ms | 12.1 ms | 68 ms | p90 | 136 |

<a id="t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 3, kits = 4, batches = 1, slots = 9, chain = 0, keys = 2, circuits = short, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run"></a>bytes-first | 510 kB | 508 kB | 512 kB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run"></a>wall-first | 964 ms | 964 ms | 968 ms | median | 4 |

<a id="t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys3-circuits-short-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 3, kits = 4, batches = 1, slots = 9, chain = 0, keys = 3, circuits = short, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys3-circuits-short-keygen-run"></a>bytes-first | 454 kB | 450 kB | 457 kB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch3-kits4-batches1-slots9-chain0-keys3-circuits-short-keygen-run"></a>wall-first | 1.02 s | 1.01 s | 1.03 s | median | 4 |

<a id="t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 36, kits = 288, batches = 4, slots = 9, chain = 1, keys = 2, circuits = deep, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>accept | 0.569 | 0.569 | 0.569 | mean | 144 |
| <a id="attempts-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>attempts | 1.76 | 1.76 | 1.76 | mean | 82 |
| <a id="bodies-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bodies | 1.76 | 1.76 | 1.76 | mean | 82 |
| <a id="bytes-attempt-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 38.4 kB | 38.4 kB | 38.4 kB | mean | 144 |
| <a id="bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 760 kB | 760 kB | 760 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.32 kB | 1.32 kB | 1.32 kB | mean | 288 |
| <a id="bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-later | 78.6 kB | 78.6 kB | 78.6 kB | mean | 82 |
| <a id="bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-offline | 71.9 kB | 71.9 kB | 71.9 kB | mean | 82 |
| <a id="bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>bytes-online | 6.66 kB | 6.66 kB | 6.66 kB | mean | 82 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 43.8 MB | 43.8 MB | 43.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.93 MB | 2.93 MB | 2.93 MB | mean | 82 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2.87 MB | 2.87 MB | 2.87 MB | mean | 82 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 64.7 kB | 64.7 kB | 64.7 kB | mean | 82 |
| <a id="cpu-coordinator-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 47.3 ms | 47.3 ms | 47.3 ms | median | 82 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 320 ms | 320 ms | 320 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 38.1 ms | 38.1 ms | 38.1 ms | median | 82 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 9.18 ms | 9.18 ms | 9.18 ms | median | 82 |
| <a id="cpu-party-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party | 49.3 ms | 49.3 ms | 49.3 ms | median | 82 |
| <a id="cpu-party-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.26 s | 2.26 s | 2.26 s | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 46 ms | 46 ms | 46 ms | median | 82 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.19 s | 2.19 s | 2.19 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 40.3 ms | 40.3 ms | 40.3 ms | median | 82 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 8.41 ms | 8.41 ms | 8.41 ms | median | 82 |
| <a id="cpu-party-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 40.9 ms | 40.9 ms | 40.9 ms | median | 82 |
| <a id="cpu-party-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 8.64 ms | 8.64 ms | 8.64 ms | median | 82 |
| <a id="format-rate-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>format-rate | 0.953 | 0.953 | 0.953 | mean | 86 |
| <a id="in-bytes-attempt-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 29.3 kB | 29.3 kB | 29.3 kB | mean | 144 |
| <a id="in-bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 883 kB | 883 kB | 883 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.87 kB | 1.87 kB | 1.87 kB | mean | 288 |
| <a id="in-bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 61.5 kB | 61.5 kB | 61.5 kB | mean | 82 |
| <a id="in-bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 58 kB | 58 kB | 58 kB | mean | 82 |
| <a id="in-bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 3.58 kB | 3.58 kB | 3.58 kB | mean | 82 |
| <a id="kits-used-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>kits-used | 3.24 | 3.24 | 3.24 | mean | 82 |
| <a id="rounds-attempts-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online | 3.95 | 3.95 | 3.95 | mean | 82 |
| <a id="rounds-online-p90-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 5 | 3 | 12 | p90 | 82 |
| <a id="store-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>store | 66.2 kB | 66.2 kB | 66.2 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>store-pool | 269 kB | 269 kB | 269 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>test-rate | 0.597 | 0.597 | 0.597 | mean | 144 |
| <a id="verify-bytes-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>wall | 99.4 ms | 99.4 ms | 99.4 ms | median | 82 |
| <a id="wall-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.61 s | 2.61 s | 2.61 s | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>wall-offline | 81.3 ms | 81.3 ms | 81.3 ms | median | 82 |
| <a id="wall-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>wall-online | 18.1 ms | 18.1 ms | 18.1 ms | median | 82 |
| <a id="wall-online-p90-t34-n50-f16-batch36-kits288-batches4-slots9-chain1-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 26.1 ms | 16 ms | 48.7 ms | p90 | 82 |

<a id="t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 36, kits = 288, batches = 4, slots = 9, chain = 3, keys = 2, circuits = deep, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>accept | 0.569 | 0.569 | 0.569 | mean | 144 |
| <a id="attempts-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>attempts | 1.76 | 1.76 | 1.76 | mean | 82 |
| <a id="bodies-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bodies | 3.24 | 3.24 | 3.24 | mean | 82 |
| <a id="bytes-attempt-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 38.4 kB | 38.4 kB | 38.4 kB | mean | 144 |
| <a id="bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 760 kB | 760 kB | 760 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.32 kB | 1.32 kB | 1.32 kB | mean | 288 |
| <a id="bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-later | 82.5 kB | 82.5 kB | 82.5 kB | mean | 82 |
| <a id="bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-offline | 71.9 kB | 71.9 kB | 71.9 kB | mean | 82 |
| <a id="bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>bytes-online | 10.6 kB | 10.6 kB | 10.6 kB | mean | 82 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 43.8 MB | 43.8 MB | 43.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.93 MB | 2.93 MB | 2.93 MB | mean | 82 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2.87 MB | 2.87 MB | 2.87 MB | mean | 82 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 64.4 kB | 64.4 kB | 64.4 kB | mean | 82 |
| <a id="cpu-coordinator-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 50.3 ms | 50.3 ms | 50.3 ms | median | 82 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 336 ms | 336 ms | 336 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 41.3 ms | 41.3 ms | 41.3 ms | median | 82 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 8.96 ms | 8.96 ms | 8.96 ms | median | 82 |
| <a id="cpu-party-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party | 50.6 ms | 50.6 ms | 50.6 ms | median | 82 |
| <a id="cpu-party-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.38 s | 2.38 s | 2.38 s | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 47.1 ms | 47.1 ms | 47.1 ms | median | 82 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.22 s | 2.22 s | 2.22 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 41 ms | 41 ms | 41 ms | median | 82 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 8.91 ms | 8.91 ms | 8.91 ms | median | 82 |
| <a id="cpu-party-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 42.1 ms | 42.1 ms | 42.1 ms | median | 82 |
| <a id="cpu-party-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 9.57 ms | 9.57 ms | 9.57 ms | median | 82 |
| <a id="format-rate-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>format-rate | 0.953 | 0.953 | 0.953 | mean | 86 |
| <a id="in-bytes-attempt-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 29.3 kB | 29.3 kB | 29.3 kB | mean | 144 |
| <a id="in-bytes-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 883 kB | 883 kB | 883 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.87 kB | 1.87 kB | 1.87 kB | mean | 288 |
| <a id="in-bytes-later-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 61.5 kB | 61.5 kB | 61.5 kB | mean | 82 |
| <a id="in-bytes-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 58 kB | 58 kB | 58 kB | mean | 82 |
| <a id="in-bytes-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 3.57 kB | 3.57 kB | 3.57 kB | mean | 82 |
| <a id="kits-used-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>kits-used | 3.24 | 3.24 | 3.24 | mean | 82 |
| <a id="rounds-attempts-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online | 3.29 | 3.29 | 3.29 | mean | 82 |
| <a id="rounds-online-p90-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 82 |
| <a id="store-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>store | 66.2 kB | 66.2 kB | 66.2 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>store-pool | 269 kB | 269 kB | 269 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>test-rate | 0.597 | 0.597 | 0.597 | mean | 144 |
| <a id="verify-bytes-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>verify-time | 100 µs | 99.9 µs | 100 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>wall | 105 ms | 105 ms | 105 ms | median | 82 |
| <a id="wall-keygen-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.77 s | 2.77 s | 2.77 s | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>wall-offline | 85.9 ms | 85.9 ms | 85.9 ms | median | 82 |
| <a id="wall-online-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>wall-online | 19 ms | 19 ms | 19 ms | median | 82 |
| <a id="wall-online-p90-t34-n50-f16-batch36-kits288-batches4-slots9-chain3-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 29.2 ms | 16.8 ms | 50.2 ms | p90 | 82 |

<a id="t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 36, kits = 288, batches = 8, slots = 9, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.583 | 0.583 | 0.583 | mean | 288 |
| <a id="attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.71 | 1.71 | 1.71 | mean | 168 |
| <a id="bodies-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.71 | 1.71 | 1.71 | mean | 168 |
| <a id="bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 38.4 kB | 38.4 kB | 38.4 kB | mean | 288 |
| <a id="bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 760 kB | 760 kB | 760 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.32 kB | 1.32 kB | 1.32 kB | mean | 288 |
| <a id="bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 73.6 kB | 73.6 kB | 73.6 kB | mean | 168 |
| <a id="bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 68 kB | 68 kB | 68 kB | mean | 168 |
| <a id="bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 5.62 kB | 5.62 kB | 5.62 kB | mean | 168 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 43.8 MB | 43.8 MB | 43.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.68 MB | 2.68 MB | 2.68 MB | mean | 168 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2.64 MB | 2.64 MB | 2.64 MB | mean | 168 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 36 kB | 36 kB | 36 kB | mean | 168 |
| <a id="cpu-coordinator-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 43.9 ms | 43.9 ms | 43.9 ms | median | 168 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 338 ms | 338 ms | 338 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 38.5 ms | 38.5 ms | 38.5 ms | median | 168 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5.37 ms | 5.37 ms | 5.37 ms | median | 168 |
| <a id="cpu-party-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 42.1 ms | 42.1 ms | 42.1 ms | median | 168 |
| <a id="cpu-party-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.27 s | 2.27 s | 2.27 s | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 40.2 ms | 40.2 ms | 40.2 ms | median | 168 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.2 s | 2.2 s | 2.2 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 37 ms | 37 ms | 37 ms | median | 168 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.74 ms | 4.74 ms | 4.74 ms | median | 168 |
| <a id="cpu-party-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 37.4 ms | 37.4 ms | 37.4 ms | median | 168 |
| <a id="cpu-party-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 4.92 ms | 4.92 ms | 4.92 ms | median | 168 |
| <a id="format-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.966 | 0.966 | 0.966 | mean | 174 |
| <a id="in-bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 29.3 kB | 29.3 kB | 29.3 kB | mean | 288 |
| <a id="in-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 883 kB | 883 kB | 883 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.87 kB | 1.87 kB | 1.87 kB | mean | 288 |
| <a id="in-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 55.3 kB | 55.3 kB | 55.3 kB | mean | 168 |
| <a id="in-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 53.4 kB | 53.4 kB | 53.4 kB | mean | 168 |
| <a id="in-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 1.96 kB | 1.96 kB | 1.96 kB | mean | 168 |
| <a id="kits-used-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.71 | 1.71 | 1.71 | mean | 168 |
| <a id="rounds-attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 8 |
| <a id="rounds-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 52 | 52 | 52 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.14 | 5.14 | 5.14 | mean | 168 |
| <a id="rounds-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 18 | p90 | 168 |
| <a id="store-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>store | 66.2 kB | 66.2 kB | 66.2 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 269 kB | 269 kB | 269 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.604 | 0.604 | 0.604 | mean | 288 |
| <a id="verify-bytes-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>wall | 88.6 ms | 88.6 ms | 88.6 ms | median | 168 |
| <a id="wall-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.64 s | 2.64 s | 2.64 s | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 78 ms | 78 ms | 78 ms | median | 168 |
| <a id="wall-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 10.6 ms | 10.6 ms | 10.6 ms | median | 168 |
| <a id="wall-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 17.5 ms | 5.98 ms | 77.9 ms | p90 | 168 |

<a id="t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 36, kits = 288, batches = 8, slots = 9, chain = 0, keys = 3, circuits = deep, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>accept | 0.552 | 0.552 | 0.552 | mean | 288 |
| <a id="attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>attempts | 1.81 | 1.81 | 1.81 | mean | 159 |
| <a id="bodies-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bodies | 1.81 | 1.81 | 1.81 | mean | 159 |
| <a id="bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-attempt | 30.3 kB | 30.3 kB | 30.3 kB | mean | 288 |
| <a id="bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-keygen | 774 kB | 774 kB | 774 kB | mean | 1 |
| <a id="bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-kit | 1.32 kB | 1.32 kB | 1.32 kB | mean | 288 |
| <a id="bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-later | 63.2 kB | 63.2 kB | 63.2 kB | mean | 159 |
| <a id="bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-offline | 57.2 kB | 57.2 kB | 57.2 kB | mean | 159 |
| <a id="bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>bytes-online | 5.93 kB | 5.93 kB | 5.93 kB | mean | 159 |
| <a id="coordinator-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 44.6 MB | 44.6 MB | 44.6 MB | mean | 1 |
| <a id="coordinator-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-later | 2.83 MB | 2.83 MB | 2.83 MB | mean | 159 |
| <a id="coordinator-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 2.79 MB | 2.79 MB | 2.79 MB | mean | 159 |
| <a id="coordinator-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-online | 38.1 kB | 38.1 kB | 38.1 kB | mean | 159 |
| <a id="cpu-coordinator-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator | 54.4 ms | 54.4 ms | 54.4 ms | median | 159 |
| <a id="cpu-coordinator-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 334 ms | 334 ms | 334 ms | median | 1 |
| <a id="cpu-coordinator-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 49.4 ms | 49.4 ms | 49.4 ms | median | 159 |
| <a id="cpu-coordinator-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5 ms | 5 ms | 5 ms | median | 159 |
| <a id="cpu-party-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party | 47 ms | 47 ms | 47 ms | median | 159 |
| <a id="cpu-party-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-keygen | 2.27 s | 2.27 s | 2.27 s | median | 1 |
| <a id="cpu-party-mean-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean | 44.9 ms | 44.9 ms | 44.9 ms | median | 159 |
| <a id="cpu-party-mean-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 2.2 s | 2.2 s | 2.2 s | median | 1 |
| <a id="cpu-party-mean-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 41.6 ms | 41.6 ms | 41.6 ms | median | 159 |
| <a id="cpu-party-mean-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-online | 4.97 ms | 4.97 ms | 4.97 ms | median | 159 |
| <a id="cpu-party-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-offline | 42 ms | 42 ms | 42 ms | median | 159 |
| <a id="cpu-party-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-online | 5.21 ms | 5.21 ms | 5.21 ms | median | 159 |
| <a id="format-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>format-rate | 0.958 | 0.958 | 0.958 | mean | 166 |
| <a id="in-bytes-attempt-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-attempt | 29.3 kB | 29.3 kB | 29.3 kB | mean | 288 |
| <a id="in-bytes-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-keygen | 900 kB | 900 kB | 900 kB | mean | 1 |
| <a id="in-bytes-kit-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-kit | 1.87 kB | 1.87 kB | 1.87 kB | mean | 288 |
| <a id="in-bytes-later-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-later | 58.5 kB | 58.5 kB | 58.5 kB | mean | 159 |
| <a id="in-bytes-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-offline | 56.4 kB | 56.4 kB | 56.4 kB | mean | 159 |
| <a id="in-bytes-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-online | 2.08 kB | 2.08 kB | 2.08 kB | mean | 159 |
| <a id="kits-used-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>kits-used | 1.81 | 1.81 | 1.81 | mean | 159 |
| <a id="rounds-attempts-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 8 |
| <a id="rounds-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>rounds-keygen | 55 | 55 | 55 | mean | 1 |
| <a id="rounds-kits-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online | 5.43 | 5.43 | 5.43 | mean | 159 |
| <a id="rounds-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 6 | 21 | p90 | 159 |
| <a id="store-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>store | 104 kB | 104 kB | 104 kB | mean | 1 |
| <a id="store-pool-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>store-pool | 269 kB | 269 kB | 269 kB | mean | 1 |
| <a id="test-rate-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>test-rate | 0.576 | 0.576 | 0.576 | mean | 288 |
| <a id="verify-bytes-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>verify-time | 99.4 µs | 99.3 µs | 99.6 µs | median | 1984 |
| <a id="wall-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>wall | 104 ms | 104 ms | 104 ms | median | 159 |
| <a id="wall-keygen-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>wall-keygen | 2.64 s | 2.64 s | 2.64 s | median | 1 |
| <a id="wall-offline-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>wall-offline | 93.3 ms | 93.3 ms | 93.3 ms | median | 159 |
| <a id="wall-online-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>wall-online | 10.6 ms | 10.6 ms | 10.6 ms | median | 159 |
| <a id="wall-online-p90-t34-n50-f16-batch36-kits288-batches8-slots9-chain0-keys3-circuits-deep-keygen-run"></a>wall-online-p90 | 17 ms | 11.1 ms | 38.5 ms | p90 | 159 |

<a id="t34-n50-f16-batch6-kits8-batches1-slots9-chain1-keys2-circuits-short-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 6, kits = 8, batches = 1, slots = 9, chain = 1, keys = 2, circuits = short, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch6-kits8-batches1-slots9-chain1-keys2-circuits-short-keygen-run"></a>bytes-first | 663 kB | 662 kB | 664 kB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch6-kits8-batches1-slots9-chain1-keys2-circuits-short-keygen-run"></a>wall-first | 953 ms | 946 ms | 963 ms | median | 4 |

<a id="t34-n50-f16-batch6-kits8-batches1-slots9-chain3-keys2-circuits-short-keygen-run"></a>

## t = 34, n = 50, f = 16, batch = 6, kits = 8, batches = 1, slots = 9, chain = 3, keys = 2, circuits = short, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t34-n50-f16-batch6-kits8-batches1-slots9-chain3-keys2-circuits-short-keygen-run"></a>bytes-first | 667 kB | 667 kB | 667 kB | mean | 4 |
| <a id="wall-first-t34-n50-f16-batch6-kits8-batches1-slots9-chain3-keys2-circuits-short-keygen-run"></a>wall-first | 998 ms | 975 ms | 1.02 s | median | 4 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run-absent0"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 17, chain = 0, keys = 2, circuits = short, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run-absent0"></a>bytes-first | 772 kB | 689 kB | 1 MB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run-absent0"></a>wall-first | 1.84 s | 1.83 s | 2.08 s | median | 4 |

<a id="t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>

## t = 67, n = 100, f = 33, batch = 68, kits = 272, batches = 4, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>accept | 0.518 | 0.518 | 0.518 | mean | 272 |
| <a id="attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>attempts | 1.93 | 1.93 | 1.93 | mean | 141 |
| <a id="bodies-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bodies | 1.93 | 1.93 | 1.93 | mean | 141 |
| <a id="bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-attempt | 24.8 kB | 24.8 kB | 24.8 kB | mean | 272 |
| <a id="bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-keygen | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-kit | 1.33 kB | 1.33 kB | 1.33 kB | mean | 272 |
| <a id="bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-later | 59.4 kB | 59.4 kB | 59.4 kB | mean | 141 |
| <a id="bytes-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-load | 123 kB | 123 kB | 123 kB | mean | 1 |
| <a id="bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-offline | 50.5 kB | 50.5 kB | 50.5 kB | mean | 141 |
| <a id="bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>bytes-online | 8.9 kB | 8.9 kB | 8.9 kB | mean | 141 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-keygen | 125 MB | 125 MB | 125 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-later | 4.41 MB | 4.41 MB | 4.41 MB | mean | 141 |
| <a id="coordinator-bytes-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-load | 18.3 MB | 18.3 MB | 18.3 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-offline | 4.11 MB | 4.11 MB | 4.11 MB | mean | 141 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>coordinator-bytes-online | 297 kB | 297 kB | 297 kB | mean | 141 |
| <a id="cpu-coordinator-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator | 81.6 ms | 81.6 ms | 81.6 ms | median | 141 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-keygen | 1.22 s | 1.22 s | 1.22 s | median | 1 |
| <a id="cpu-coordinator-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-load | 198 ms | 198 ms | 198 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-offline | 75.3 ms | 75.3 ms | 75.3 ms | median | 141 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-coordinator-online | 6.26 ms | 6.26 ms | 6.26 ms | median | 141 |
| <a id="cpu-party-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party | 35.2 ms | 35.2 ms | 35.2 ms | median | 141 |
| <a id="cpu-party-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-keygen | 1.74 s | 1.74 s | 1.74 s | median | 1 |
| <a id="cpu-party-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-load | 46.6 ms | 46.6 ms | 46.6 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean | 31.6 ms | 31.6 ms | 31.6 ms | median | 141 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-keygen | 1.71 s | 1.71 s | 1.71 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-offline | 27.3 ms | 27.3 ms | 27.3 ms | median | 141 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-mean-online | 6.35 ms | 6.35 ms | 6.35 ms | median | 141 |
| <a id="cpu-party-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-offline | 28.8 ms | 28.8 ms | 28.8 ms | median | 141 |
| <a id="cpu-party-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>cpu-party-online | 6.71 ms | 6.71 ms | 6.71 ms | median | 141 |
| <a id="format-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>format-rate | 0.934 | 0.934 | 0.934 | mean | 151 |
| <a id="in-bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 272 |
| <a id="in-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-kit | 2.54 kB | 2.54 kB | 2.54 kB | mean | 272 |
| <a id="in-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-later | 46.2 kB | 46.2 kB | 46.2 kB | mean | 141 |
| <a id="in-bytes-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-load | 184 kB | 184 kB | 184 kB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-offline | 41.8 kB | 41.8 kB | 41.8 kB | mean | 141 |
| <a id="in-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>in-bytes-online | 4.43 kB | 4.43 kB | 4.43 kB | mean | 141 |
| <a id="kits-used-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>kits-used | 1.93 | 1.93 | 1.93 | mean | 141 |
| <a id="rounds-attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-keygen | 50 | 50 | 50 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-load | 14 | 14 | 14 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online | 5.79 | 5.79 | 5.79 | mean | 141 |
| <a id="rounds-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>rounds-online-p90 | 9 | 3 | 27 | p90 | 141 |
| <a id="store-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store | 31.9 kB | 31.9 kB | 31.9 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>store-pool | 550 kB | 550 kB | 550 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>test-rate | 0.555 | 0.555 | 0.555 | mean | 272 |
| <a id="verify-bytes-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>verify-time | 99.3 µs | 99.2 µs | 99.4 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall | 121 ms | 121 ms | 121 ms | median | 141 |
| <a id="wall-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-keygen | 3.01 s | 3.01 s | 3.01 s | median | 1 |
| <a id="wall-load-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-load | 245 ms | 245 ms | 245 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-offline | 107 ms | 107 ms | 107 ms | median | 141 |
| <a id="wall-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online | 13.5 ms | 13.5 ms | 13.5 ms | median | 141 |
| <a id="wall-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run-absent0"></a>wall-online-p90 | 25.2 ms | 7.15 ms | 73.8 ms | p90 | 141 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent16"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 9, chain = 0, keys = 2, circuits = short, keygen = run, absent = 16

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent16"></a>bytes-first | 689 kB | 686 kB | 692 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots9-chain0-keys2-circuits-short-keygen-run-absent16"></a>wall-first | 1.65 s | 1.64 s | 1.68 s | median | 4 |

<a id="t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>

## t = 67, n = 100, f = 33, batch = 36, kits = 288, batches = 8, slots = 9, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 16

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>accept | 0.545 | 0.545 | 0.545 | mean | 288 |
| <a id="attempts-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>attempts | 1.83 | 1.83 | 1.83 | mean | 157 |
| <a id="bodies-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bodies | 1.83 | 1.83 | 1.83 | mean | 157 |
| <a id="bytes-attempt-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-attempt | 40.7 kB | 40.7 kB | 40.7 kB | mean | 288 |
| <a id="bytes-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-keygen | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-kit | 1.41 kB | 1.41 kB | 1.41 kB | mean | 288 |
| <a id="bytes-later-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-later | 86.1 kB | 86.1 kB | 86.1 kB | mean | 157 |
| <a id="bytes-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-load | 117 kB | 117 kB | 117 kB | mean | 1 |
| <a id="bytes-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-offline | 77.2 kB | 77.2 kB | 77.2 kB | mean | 157 |
| <a id="bytes-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>bytes-online | 8.89 kB | 8.89 kB | 8.89 kB | mean | 157 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-keygen | 125 MB | 125 MB | 125 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-later | 4.93 MB | 4.93 MB | 4.93 MB | mean | 157 |
| <a id="coordinator-bytes-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-load | 11.6 MB | 11.6 MB | 11.6 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-offline | 4.65 MB | 4.65 MB | 4.65 MB | mean | 157 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>coordinator-bytes-online | 282 kB | 282 kB | 282 kB | mean | 157 |
| <a id="cpu-coordinator-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator | 97.7 ms | 97.7 ms | 97.7 ms | median | 157 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-keygen | 1.23 s | 1.23 s | 1.23 s | median | 1 |
| <a id="cpu-coordinator-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-load | 149 ms | 149 ms | 149 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-offline | 91.6 ms | 91.6 ms | 91.6 ms | median | 157 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-coordinator-online | 6.12 ms | 6.12 ms | 6.12 ms | median | 157 |
| <a id="cpu-party-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party | 50 ms | 50 ms | 50 ms | median | 157 |
| <a id="cpu-party-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-keygen | 1.77 s | 1.77 s | 1.77 s | median | 1 |
| <a id="cpu-party-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-load | 46.6 ms | 46.6 ms | 46.6 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean | 48.2 ms | 48.2 ms | 48.2 ms | median | 157 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-offline | 43.3 ms | 43.3 ms | 43.3 ms | median | 157 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-mean-online | 6.1 ms | 6.1 ms | 6.1 ms | median | 157 |
| <a id="cpu-party-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-offline | 43.8 ms | 43.8 ms | 43.8 ms | median | 157 |
| <a id="cpu-party-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>cpu-party-online | 6.25 ms | 6.25 ms | 6.25 ms | median | 157 |
| <a id="format-rate-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>format-rate | 0.946 | 0.946 | 0.946 | mean | 166 |
| <a id="in-bytes-attempt-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-attempt | 28.6 kB | 28.6 kB | 28.6 kB | mean | 288 |
| <a id="in-bytes-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-kit | 2.07 kB | 2.07 kB | 2.07 kB | mean | 288 |
| <a id="in-bytes-later-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-later | 60.4 kB | 60.4 kB | 60.4 kB | mean | 157 |
| <a id="in-bytes-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-load | 139 kB | 139 kB | 139 kB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-offline | 56.2 kB | 56.2 kB | 56.2 kB | mean | 157 |
| <a id="in-bytes-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>in-bytes-online | 4.21 kB | 4.21 kB | 4.21 kB | mean | 157 |
| <a id="kits-used-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>kits-used | 1.83 | 1.83 | 1.83 | mean | 157 |
| <a id="rounds-attempts-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-attempts | 76 | 76 | 76 | mean | 8 |
| <a id="rounds-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-keygen | 50 | 50 | 50 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-load | 14 | 14 | 14 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-online | 5.5 | 5.5 | 5.5 | mean | 157 |
| <a id="rounds-online-p90-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>rounds-online-p90 | 9 | 3 | 24 | p90 | 157 |
| <a id="store-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>store | 31.9 kB | 31.9 kB | 31.9 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>store-pool | 361 kB | 361 kB | 361 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>test-rate | 0.576 | 0.576 | 0.576 | mean | 288 |
| <a id="verify-bytes-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall | 150 ms | 150 ms | 150 ms | median | 157 |
| <a id="wall-keygen-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-keygen | 3.13 s | 3.13 s | 3.13 s | median | 1 |
| <a id="wall-load-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-load | 197 ms | 197 ms | 197 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-offline | 138 ms | 138 ms | 138 ms | median | 157 |
| <a id="wall-online-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-online | 12.7 ms | 12.7 ms | 12.7 ms | median | 157 |
| <a id="wall-online-p90-t67-n100-f33-batch36-kits288-batches8-slots9-chain0-keys2-circuits-deep-keygen-run-absent16"></a>wall-online-p90 | 26.1 ms | 7.02 ms | 54.5 ms | p90 | 157 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent33"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 1, chain = 0, keys = 2, circuits = short, keygen = run, absent = 33

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent33"></a>bytes-first | 1.46 MB | 1.46 MB | 1.47 MB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots1-chain0-keys2-circuits-short-keygen-run-absent33"></a>wall-first | 2.52 s | 2.46 s | 2.58 s | median | 4 |

<a id="t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>

## t = 67, n = 100, f = 33, batch = 32, kits = 256, batches = 8, slots = 1, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 33

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>accept | 0.578 | 0.578 | 0.578 | mean | 256 |
| <a id="attempts-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>attempts | 1.73 | 1.73 | 1.73 | mean | 148 |
| <a id="bodies-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bodies | 1.73 | 1.73 | 1.73 | mean | 148 |
| <a id="bytes-attempt-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-attempt | 229 kB | 229 kB | 229 kB | mean | 256 |
| <a id="bytes-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-keygen | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-kit | 3.89 kB | 3.89 kB | 3.89 kB | mean | 256 |
| <a id="bytes-later-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-later | 417 kB | 417 kB | 417 kB | mean | 148 |
| <a id="bytes-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-load | 113 kB | 113 kB | 113 kB | mean | 1 |
| <a id="bytes-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-offline | 403 kB | 403 kB | 403 kB | mean | 148 |
| <a id="bytes-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>bytes-online | 13.9 kB | 13.9 kB | 13.9 kB | mean | 148 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>coordinator-bytes-keygen | 125 MB | 125 MB | 125 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>coordinator-bytes-later | 19.1 MB | 19.1 MB | 19.1 MB | mean | 148 |
| <a id="coordinator-bytes-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>coordinator-bytes-load | 6.11 MB | 6.11 MB | 6.11 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>coordinator-bytes-offline | 18.9 MB | 18.9 MB | 18.9 MB | mean | 148 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>coordinator-bytes-online | 266 kB | 266 kB | 266 kB | mean | 148 |
| <a id="cpu-coordinator-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-coordinator | 480 ms | 480 ms | 480 ms | median | 148 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-coordinator-keygen | 1.37 s | 1.37 s | 1.37 s | median | 1 |
| <a id="cpu-coordinator-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-coordinator-load | 112 ms | 112 ms | 112 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-coordinator-offline | 473 ms | 473 ms | 473 ms | median | 148 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-coordinator-online | 7.5 ms | 7.5 ms | 7.5 ms | median | 148 |
| <a id="cpu-party-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party | 333 ms | 333 ms | 333 ms | median | 148 |
| <a id="cpu-party-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-keygen | 1.81 s | 1.81 s | 1.81 s | median | 1 |
| <a id="cpu-party-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-load | 25.9 ms | 25.9 ms | 25.9 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-mean | 327 ms | 327 ms | 327 ms | median | 148 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-mean-keygen | 1.77 s | 1.77 s | 1.77 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-mean-offline | 321 ms | 321 ms | 321 ms | median | 148 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-mean-online | 6.61 ms | 6.61 ms | 6.61 ms | median | 148 |
| <a id="cpu-party-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-offline | 325 ms | 325 ms | 325 ms | median | 148 |
| <a id="cpu-party-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>cpu-party-online | 8.04 ms | 8.04 ms | 8.04 ms | median | 148 |
| <a id="format-rate-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>format-rate | 0.931 | 0.931 | 0.931 | mean | 159 |
| <a id="in-bytes-attempt-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-attempt | 167 kB | 167 kB | 167 kB | mean | 256 |
| <a id="in-bytes-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-kit | 4.3 kB | 4.3 kB | 4.3 kB | mean | 256 |
| <a id="in-bytes-later-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-later | 301 kB | 301 kB | 301 kB | mean | 148 |
| <a id="in-bytes-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-load | 93.5 kB | 93.5 kB | 93.5 kB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-offline | 297 kB | 297 kB | 297 kB | mean | 148 |
| <a id="in-bytes-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>in-bytes-online | 3.97 kB | 3.97 kB | 3.97 kB | mean | 148 |
| <a id="kits-used-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>kits-used | 1.73 | 1.73 | 1.73 | mean | 148 |
| <a id="rounds-attempts-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-attempts | 77 | 77 | 77 | mean | 8 |
| <a id="rounds-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-keygen | 50 | 50 | 50 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-kits | 25 | 25 | 25 | mean | 1 |
| <a id="rounds-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-load | 13 | 13 | 13 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-online | 5.19 | 5.19 | 5.19 | mean | 148 |
| <a id="rounds-online-p90-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 148 |
| <a id="store-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>store | 31.9 kB | 31.9 kB | 31.9 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>store-pool | 429 kB | 429 kB | 429 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>test-rate | 0.621 | 0.621 | 0.621 | mean | 256 |
| <a id="verify-bytes-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall | 853 ms | 853 ms | 853 ms | median | 148 |
| <a id="wall-keygen-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall-keygen | 3.25 s | 3.25 s | 3.25 s | median | 1 |
| <a id="wall-load-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall-load | 139 ms | 139 ms | 139 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall-offline | 831 ms | 831 ms | 831 ms | median | 148 |
| <a id="wall-online-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall-online | 22.5 ms | 22.5 ms | 22.5 ms | median | 148 |
| <a id="wall-online-p90-t67-n100-f33-batch32-kits256-batches8-slots1-chain0-keys2-circuits-deep-keygen-run-absent33"></a>wall-online-p90 | 38.9 ms | 15.2 ms | 239 ms | p90 | 148 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots15-chain0-keys2-circuits-short-keygen-run-absent4"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 15, chain = 0, keys = 2, circuits = short, keygen = run, absent = 4

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots15-chain0-keys2-circuits-short-keygen-run-absent4"></a>bytes-first | 671 kB | 668 kB | 674 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots15-chain0-keys2-circuits-short-keygen-run-absent4"></a>wall-first | 1.58 s | 1.57 s | 1.59 s | median | 4 |

<a id="t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>

## t = 67, n = 100, f = 33, batch = 60, kits = 300, batches = 5, slots = 15, chain = 0, keys = 2, circuits = deep, keygen = run, absent = 4

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>accept | 0.587 | 0.587 | 0.587 | mean | 300 |
| <a id="attempts-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>attempts | 1.7 | 1.7 | 1.7 | mean | 176 |
| <a id="bodies-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bodies | 1.7 | 1.7 | 1.7 | mean | 176 |
| <a id="bytes-attempt-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-attempt | 27.3 kB | 27.3 kB | 27.3 kB | mean | 300 |
| <a id="bytes-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-keygen | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-kit | 1.25 kB | 1.25 kB | 1.25 kB | mean | 300 |
| <a id="bytes-later-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-later | 57 kB | 57 kB | 57 kB | mean | 176 |
| <a id="bytes-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-load | 126 kB | 126 kB | 126 kB | mean | 1 |
| <a id="bytes-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-offline | 48.7 kB | 48.7 kB | 48.7 kB | mean | 176 |
| <a id="bytes-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>bytes-online | 8.26 kB | 8.26 kB | 8.26 kB | mean | 176 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>coordinator-bytes-keygen | 125 MB | 125 MB | 125 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>coordinator-bytes-later | 3.95 MB | 3.95 MB | 3.95 MB | mean | 176 |
| <a id="coordinator-bytes-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>coordinator-bytes-load | 16.5 MB | 16.5 MB | 16.5 MB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>coordinator-bytes-offline | 3.69 MB | 3.69 MB | 3.69 MB | mean | 176 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>coordinator-bytes-online | 262 kB | 262 kB | 262 kB | mean | 176 |
| <a id="cpu-coordinator-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-coordinator | 68.9 ms | 68.9 ms | 68.9 ms | median | 176 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-coordinator-keygen | 1.28 s | 1.28 s | 1.28 s | median | 1 |
| <a id="cpu-coordinator-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-coordinator-load | 171 ms | 171 ms | 171 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-coordinator-offline | 63.7 ms | 63.7 ms | 63.7 ms | median | 176 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-coordinator-online | 5.22 ms | 5.22 ms | 5.22 ms | median | 176 |
| <a id="cpu-party-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party | 32.2 ms | 32.2 ms | 32.2 ms | median | 176 |
| <a id="cpu-party-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-keygen | 1.76 s | 1.76 s | 1.76 s | median | 1 |
| <a id="cpu-party-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-load | 38.3 ms | 38.3 ms | 38.3 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-mean | 30.1 ms | 30.1 ms | 30.1 ms | median | 176 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-mean-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-mean-offline | 26.2 ms | 26.2 ms | 26.2 ms | median | 176 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-mean-online | 5.63 ms | 5.63 ms | 5.63 ms | median | 176 |
| <a id="cpu-party-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-offline | 26.5 ms | 26.5 ms | 26.5 ms | median | 176 |
| <a id="cpu-party-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>cpu-party-online | 6.02 ms | 6.02 ms | 6.02 ms | median | 176 |
| <a id="format-rate-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>format-rate | 0.941 | 0.941 | 0.941 | mean | 187 |
| <a id="in-bytes-attempt-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-attempt | 20.6 kB | 20.6 kB | 20.6 kB | mean | 300 |
| <a id="in-bytes-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-kit | 2.22 kB | 2.22 kB | 2.22 kB | mean | 300 |
| <a id="in-bytes-later-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-later | 42.8 kB | 42.8 kB | 42.8 kB | mean | 176 |
| <a id="in-bytes-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-load | 172 kB | 172 kB | 172 kB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-offline | 38.9 kB | 38.9 kB | 38.9 kB | mean | 176 |
| <a id="in-bytes-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>in-bytes-online | 3.91 kB | 3.91 kB | 3.91 kB | mean | 176 |
| <a id="kits-used-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>kits-used | 1.7 | 1.7 | 1.7 | mean | 176 |
| <a id="rounds-attempts-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-attempts | 76 | 76 | 76 | mean | 5 |
| <a id="rounds-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-keygen | 50 | 50 | 50 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-load | 14 | 14 | 14 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-online | 5.11 | 5.11 | 5.11 | mean | 176 |
| <a id="rounds-online-p90-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 176 |
| <a id="store-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>store | 31.9 kB | 31.9 kB | 31.9 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>store-pool | 521 kB | 521 kB | 521 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>test-rate | 0.623 | 0.623 | 0.623 | mean | 300 |
| <a id="verify-bytes-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>verify-time | 99.7 µs | 99.6 µs | 99.8 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall | 103 ms | 103 ms | 103 ms | median | 176 |
| <a id="wall-keygen-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall-keygen | 3.07 s | 3.07 s | 3.07 s | median | 1 |
| <a id="wall-load-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall-load | 210 ms | 210 ms | 210 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall-offline | 91.2 ms | 91.2 ms | 91.2 ms | median | 176 |
| <a id="wall-online-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall-online | 11.4 ms | 11.4 ms | 11.4 ms | median | 176 |
| <a id="wall-online-p90-t67-n100-f33-batch60-kits300-batches5-slots15-chain0-keys2-circuits-deep-keygen-run-absent4"></a>wall-online-p90 | 19.4 ms | 6.7 ms | 46.6 ms | p90 | 176 |

<a id="t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 136, kits = 544, batches = 4, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.518 | 0.518 | 0.518 | mean | 544 |
| <a id="attempts-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.93 | 1.93 | 1.93 | mean | 282 |
| <a id="bodies-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.93 | 1.93 | 1.93 | mean | 282 |
| <a id="bytes-attempt-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 24 kB | 24 kB | 24 kB | mean | 544 |
| <a id="bytes-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 932 B | 932 B | 932 B | mean | 544 |
| <a id="bytes-later-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 59 kB | 59 kB | 59 kB | mean | 282 |
| <a id="bytes-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 48.1 kB | 48.1 kB | 48.1 kB | mean | 282 |
| <a id="bytes-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 11 kB | 11 kB | 11 kB | mean | 282 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 3.8 MB | 3.8 MB | 3.8 MB | mean | 282 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 3.65 MB | 3.65 MB | 3.65 MB | mean | 282 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 153 kB | 153 kB | 153 kB | mean | 282 |
| <a id="cpu-coordinator-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 75.8 ms | 75.8 ms | 75.8 ms | median | 282 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.15 s | 1.15 s | 1.15 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 69.3 ms | 69.3 ms | 69.3 ms | median | 282 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 6.49 ms | 6.49 ms | 6.49 ms | median | 282 |
| <a id="cpu-party-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 32.7 ms | 32.7 ms | 32.7 ms | median | 282 |
| <a id="cpu-party-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 29.9 ms | 29.9 ms | 29.9 ms | median | 282 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.68 s | 1.68 s | 1.68 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 25.5 ms | 25.5 ms | 25.5 ms | median | 282 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 6.59 ms | 6.59 ms | 6.59 ms | median | 282 |
| <a id="cpu-party-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 25.9 ms | 25.9 ms | 25.9 ms | median | 282 |
| <a id="cpu-party-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 7.13 ms | 7.13 ms | 7.13 ms | median | 282 |
| <a id="format-rate-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.966 | 0.966 | 0.966 | mean | 292 |
| <a id="in-bytes-attempt-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 17.8 kB | 17.8 kB | 17.8 kB | mean | 544 |
| <a id="in-bytes-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 1.46 kB | 1.46 kB | 1.46 kB | mean | 544 |
| <a id="in-bytes-later-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 41.4 kB | 41.4 kB | 41.4 kB | mean | 282 |
| <a id="in-bytes-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 37.1 kB | 37.1 kB | 37.1 kB | mean | 282 |
| <a id="in-bytes-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 4.32 kB | 4.32 kB | 4.32 kB | mean | 282 |
| <a id="kits-used-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.93 | 1.93 | 1.93 | mean | 282 |
| <a id="rounds-attempts-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 24 | 24 | 24 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.79 | 5.79 | 5.79 | mean | 282 |
| <a id="rounds-online-p90-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 12 | 6 | 24 | p90 | 282 |
| <a id="store-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 989 kB | 989 kB | 989 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.537 | 0.537 | 0.537 | mean | 544 |
| <a id="verify-bytes-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 99.2 µs | 99.1 µs | 99.3 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall | 110 ms | 110 ms | 110 ms | median | 282 |
| <a id="wall-keygen-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.9 s | 2.9 s | 2.9 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 95.9 ms | 95.9 ms | 95.9 ms | median | 282 |
| <a id="wall-online-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 13.9 ms | 13.9 ms | 13.9 ms | median | 282 |
| <a id="wall-online-p90-t67-n100-f33-batch136-kits544-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 28.1 ms | 14 ms | 55.6 ms | p90 | 282 |

<a id="t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 17, kits = 136, batches = 8, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.618 | 0.618 | 0.618 | mean | 136 |
| <a id="attempts-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.62 | 1.62 | 1.62 | mean | 84 |
| <a id="bodies-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.62 | 1.62 | 1.62 | mean | 84 |
| <a id="bytes-attempt-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 33.6 kB | 33.6 kB | 33.6 kB | mean | 136 |
| <a id="bytes-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 2.21 kB | 2.21 kB | 2.21 kB | mean | 136 |
| <a id="bytes-later-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 66.8 kB | 66.8 kB | 66.8 kB | mean | 84 |
| <a id="bytes-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 57.7 kB | 57.7 kB | 57.7 kB | mean | 84 |
| <a id="bytes-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 9.23 kB | 9.23 kB | 9.23 kB | mean | 84 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 5.55 MB | 5.55 MB | 5.55 MB | mean | 84 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 5.43 MB | 5.43 MB | 5.43 MB | mean | 84 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 128 kB | 128 kB | 128 kB | mean | 84 |
| <a id="cpu-coordinator-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 112 ms | 112 ms | 112 ms | median | 84 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.11 s | 1.11 s | 1.11 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 106 ms | 106 ms | 106 ms | median | 84 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5.84 ms | 5.84 ms | 5.84 ms | median | 84 |
| <a id="cpu-party-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 54.9 ms | 54.9 ms | 54.9 ms | median | 84 |
| <a id="cpu-party-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 51.8 ms | 51.8 ms | 51.8 ms | median | 84 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.68 s | 1.68 s | 1.68 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 48.1 ms | 48.1 ms | 48.1 ms | median | 84 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 5.52 ms | 5.52 ms | 5.52 ms | median | 84 |
| <a id="cpu-party-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 48.6 ms | 48.6 ms | 48.6 ms | median | 84 |
| <a id="cpu-party-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 6.79 ms | 6.79 ms | 6.79 ms | median | 84 |
| <a id="format-rate-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.966 | 0.966 | 0.966 | mean | 87 |
| <a id="in-bytes-attempt-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 29.4 kB | 29.4 kB | 29.4 kB | mean | 136 |
| <a id="in-bytes-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 4.6 kB | 4.6 kB | 4.6 kB | mean | 136 |
| <a id="in-bytes-later-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 58.7 kB | 58.7 kB | 58.7 kB | mean | 84 |
| <a id="in-bytes-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 55.1 kB | 55.1 kB | 55.1 kB | mean | 84 |
| <a id="in-bytes-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 3.63 kB | 3.63 kB | 3.63 kB | mean | 84 |
| <a id="kits-used-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.62 | 1.62 | 1.62 | mean | 84 |
| <a id="rounds-attempts-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 75 | 75 | 75 | mean | 8 |
| <a id="rounds-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 4.86 | 4.86 | 4.86 | mean | 84 |
| <a id="rounds-online-p90-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 8.1 | 3 | 21 | p90 | 84 |
| <a id="store-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 141 kB | 141 kB | 141 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.64 | 0.64 | 0.64 | mean | 136 |
| <a id="verify-bytes-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall | 170 ms | 170 ms | 170 ms | median | 84 |
| <a id="wall-keygen-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.87 s | 2.87 s | 2.87 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 157 ms | 157 ms | 157 ms | median | 84 |
| <a id="wall-online-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 13.1 ms | 13.1 ms | 13.1 ms | median | 84 |
| <a id="wall-online-p90-t67-n100-f33-batch17-kits136-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 27.1 ms | 7.13 ms | 63.1 ms | p90 | 84 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 17, chain = 0, keys = 2, circuits = short, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run"></a>bytes-first | 656 kB | 573 kB | 884 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys2-circuits-short-keygen-run"></a>wall-first | 1.62 s | 1.6 s | 1.88 s | median | 4 |

<a id="t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys3-circuits-short-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 3, kits = 4, batches = 1, slots = 17, chain = 0, keys = 3, circuits = short, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys3-circuits-short-keygen-run"></a>bytes-first | 535 kB | 528 kB | 543 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch3-kits4-batches1-slots17-chain0-keys3-circuits-short-keygen-run"></a>wall-first | 1.69 s | 1.68 s | 1.71 s | median | 4 |

<a id="t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 34, kits = 136, batches = 4, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.64 | 0.64 | 0.64 | mean | 136 |
| <a id="attempts-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.56 | 1.56 | 1.56 | mean | 87 |
| <a id="bodies-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.56 | 1.56 | 1.56 | mean | 87 |
| <a id="bytes-attempt-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 27.7 kB | 27.7 kB | 27.7 kB | mean | 136 |
| <a id="bytes-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 2.21 kB | 2.21 kB | 2.21 kB | mean | 136 |
| <a id="bytes-later-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 55.7 kB | 55.7 kB | 55.7 kB | mean | 87 |
| <a id="bytes-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 46.8 kB | 46.8 kB | 46.8 kB | mean | 87 |
| <a id="bytes-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 8.91 kB | 8.91 kB | 8.91 kB | mean | 87 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 4.31 MB | 4.31 MB | 4.31 MB | mean | 87 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 4.18 MB | 4.18 MB | 4.18 MB | mean | 87 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 124 kB | 124 kB | 124 kB | mean | 87 |
| <a id="cpu-coordinator-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 90.7 ms | 90.7 ms | 90.7 ms | median | 87 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.17 s | 1.17 s | 1.17 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 85.5 ms | 85.5 ms | 85.5 ms | median | 87 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5.22 ms | 5.22 ms | 5.22 ms | median | 87 |
| <a id="cpu-party-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 36.2 ms | 36.2 ms | 36.2 ms | median | 87 |
| <a id="cpu-party-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 33.5 ms | 33.5 ms | 33.5 ms | median | 87 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.68 s | 1.68 s | 1.68 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 29.9 ms | 29.9 ms | 29.9 ms | median | 87 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 5.32 ms | 5.32 ms | 5.32 ms | median | 87 |
| <a id="cpu-party-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 30.6 ms | 30.6 ms | 30.6 ms | median | 87 |
| <a id="cpu-party-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 5.66 ms | 5.66 ms | 5.66 ms | median | 87 |
| <a id="format-rate-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.989 | 0.989 | 0.989 | mean | 88 |
| <a id="in-bytes-attempt-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 22.6 kB | 22.6 kB | 22.6 kB | mean | 136 |
| <a id="in-bytes-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 4.6 kB | 4.6 kB | 4.6 kB | mean | 136 |
| <a id="in-bytes-later-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 46 kB | 46 kB | 46 kB | mean | 87 |
| <a id="in-bytes-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 42.5 kB | 42.5 kB | 42.5 kB | mean | 87 |
| <a id="in-bytes-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 3.5 kB | 3.5 kB | 3.5 kB | mean | 87 |
| <a id="kits-used-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.56 | 1.56 | 1.56 | mean | 87 |
| <a id="rounds-attempts-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 75 | 75 | 75 | mean | 4 |
| <a id="rounds-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 4.69 | 4.69 | 4.69 | mean | 87 |
| <a id="rounds-online-p90-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 6 | 3 | 21 | p90 | 87 |
| <a id="store-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 247 kB | 247 kB | 247 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.647 | 0.647 | 0.647 | mean | 136 |
| <a id="verify-bytes-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall | 129 ms | 129 ms | 129 ms | median | 87 |
| <a id="wall-keygen-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.91 s | 2.91 s | 2.91 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 118 ms | 118 ms | 118 ms | median | 87 |
| <a id="wall-online-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 11.2 ms | 11.2 ms | 11.2 ms | median | 87 |
| <a id="wall-online-p90-t67-n100-f33-batch34-kits136-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 18 ms | 7.15 ms | 47.9 ms | p90 | 87 |

<a id="t67-n100-f33-batch6-kits8-batches1-slots17-chain1-keys2-circuits-short-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 6, kits = 8, batches = 1, slots = 17, chain = 1, keys = 2, circuits = short, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch6-kits8-batches1-slots17-chain1-keys2-circuits-short-keygen-run"></a>bytes-first | 671 kB | 666 kB | 678 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch6-kits8-batches1-slots17-chain1-keys2-circuits-short-keygen-run"></a>wall-first | 1.93 s | 1.9 s | 1.94 s | median | 4 |

<a id="t67-n100-f33-batch6-kits8-batches1-slots17-chain3-keys2-circuits-short-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 6, kits = 8, batches = 1, slots = 17, chain = 3, keys = 2, circuits = short, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f33-batch6-kits8-batches1-slots17-chain3-keys2-circuits-short-keygen-run"></a>bytes-first | 678 kB | 675 kB | 682 kB | mean | 4 |
| <a id="wall-first-t67-n100-f33-batch6-kits8-batches1-slots17-chain3-keys2-circuits-short-keygen-run"></a>wall-first | 1.96 s | 1.94 s | 1.97 s | median | 4 |

<a id="t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 68, kits = 272, batches = 2, slots = 17, chain = 1, keys = 2, circuits = deep, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>accept | 0.566 | 0.566 | 0.566 | mean | 136 |
| <a id="attempts-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>attempts | 1.77 | 1.77 | 1.77 | mean | 77 |
| <a id="bodies-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bodies | 1.77 | 1.77 | 1.77 | mean | 77 |
| <a id="bytes-attempt-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 24.8 kB | 24.8 kB | 24.8 kB | mean | 136 |
| <a id="bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 917 kB | 917 kB | 917 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.33 kB | 1.33 kB | 1.33 kB | mean | 272 |
| <a id="bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-later | 60.3 kB | 60.3 kB | 60.3 kB | mean | 77 |
| <a id="bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-offline | 48.4 kB | 48.4 kB | 48.4 kB | mean | 77 |
| <a id="bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>bytes-online | 11.9 kB | 11.9 kB | 11.9 kB | mean | 77 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 4.46 MB | 4.46 MB | 4.46 MB | mean | 77 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 4.2 MB | 4.2 MB | 4.2 MB | mean | 77 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 259 kB | 259 kB | 259 kB | mean | 77 |
| <a id="cpu-coordinator-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 84.2 ms | 84.2 ms | 84.2 ms | median | 77 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.04 s | 1.04 s | 1.04 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 72.9 ms | 72.9 ms | 72.9 ms | median | 77 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 11.3 ms | 11.3 ms | 11.3 ms | median | 77 |
| <a id="cpu-party-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party | 37.9 ms | 37.9 ms | 37.9 ms | median | 77 |
| <a id="cpu-party-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.7 s | 1.7 s | 1.7 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 33.9 ms | 33.9 ms | 33.9 ms | median | 77 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.67 s | 1.67 s | 1.67 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 27.2 ms | 27.2 ms | 27.2 ms | median | 77 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 10.1 ms | 10.1 ms | 10.1 ms | median | 77 |
| <a id="cpu-party-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 27.8 ms | 27.8 ms | 27.8 ms | median | 77 |
| <a id="cpu-party-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 10.6 ms | 10.6 ms | 10.6 ms | median | 77 |
| <a id="format-rate-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>format-rate | 0.951 | 0.951 | 0.951 | mean | 81 |
| <a id="in-bytes-attempt-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 136 |
| <a id="in-bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 2.54 kB | 2.54 kB | 2.54 kB | mean | 272 |
| <a id="in-bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 50.1 kB | 50.1 kB | 50.1 kB | mean | 77 |
| <a id="in-bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 42.8 kB | 42.8 kB | 42.8 kB | mean | 77 |
| <a id="in-bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 7.38 kB | 7.38 kB | 7.38 kB | mean | 77 |
| <a id="kits-used-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>kits-used | 3.36 | 3.36 | 3.36 | mean | 77 |
| <a id="rounds-attempts-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online | 4.05 | 4.05 | 4.05 | mean | 77 |
| <a id="rounds-online-p90-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 5.4 | 3 | 18 | p90 | 77 |
| <a id="store-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>store-pool | 494 kB | 494 kB | 494 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>test-rate | 0.596 | 0.596 | 0.596 | mean | 136 |
| <a id="verify-bytes-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>wall | 125 ms | 125 ms | 125 ms | median | 77 |
| <a id="wall-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.79 s | 2.79 s | 2.79 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>wall-offline | 103 ms | 103 ms | 103 ms | median | 77 |
| <a id="wall-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>wall-online | 22.2 ms | 22.2 ms | 22.2 ms | median | 77 |
| <a id="wall-online-p90-t67-n100-f33-batch68-kits272-batches2-slots17-chain1-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 31.8 ms | 18.2 ms | 87.2 ms | p90 | 77 |

<a id="t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 68, kits = 272, batches = 2, slots = 17, chain = 3, keys = 2, circuits = deep, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>accept | 0.566 | 0.566 | 0.566 | mean | 136 |
| <a id="attempts-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>attempts | 1.77 | 1.77 | 1.77 | mean | 77 |
| <a id="bodies-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bodies | 3.36 | 3.36 | 3.36 | mean | 77 |
| <a id="bytes-attempt-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 24.8 kB | 24.8 kB | 24.8 kB | mean | 136 |
| <a id="bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 917 kB | 917 kB | 917 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.33 kB | 1.33 kB | 1.33 kB | mean | 272 |
| <a id="bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-later | 67.5 kB | 67.5 kB | 67.5 kB | mean | 77 |
| <a id="bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-offline | 48.4 kB | 48.4 kB | 48.4 kB | mean | 77 |
| <a id="bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>bytes-online | 19.1 kB | 19.1 kB | 19.1 kB | mean | 77 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 4.46 MB | 4.46 MB | 4.46 MB | mean | 77 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 4.2 MB | 4.2 MB | 4.2 MB | mean | 77 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 258 kB | 258 kB | 258 kB | mean | 77 |
| <a id="cpu-coordinator-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 88.1 ms | 88.1 ms | 88.1 ms | median | 77 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.1 s | 1.1 s | 1.1 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 76.8 ms | 76.8 ms | 76.8 ms | median | 77 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 11.3 ms | 11.3 ms | 11.3 ms | median | 77 |
| <a id="cpu-party-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party | 39.5 ms | 39.5 ms | 39.5 ms | median | 77 |
| <a id="cpu-party-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.76 s | 1.76 s | 1.76 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 35 ms | 35 ms | 35 ms | median | 77 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.7 s | 1.7 s | 1.7 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 27.4 ms | 27.4 ms | 27.4 ms | median | 77 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 11.4 ms | 11.4 ms | 11.4 ms | median | 77 |
| <a id="cpu-party-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 27.9 ms | 27.9 ms | 27.9 ms | median | 77 |
| <a id="cpu-party-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 11.8 ms | 11.8 ms | 11.8 ms | median | 77 |
| <a id="format-rate-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>format-rate | 0.951 | 0.951 | 0.951 | mean | 81 |
| <a id="in-bytes-attempt-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 136 |
| <a id="in-bytes-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 2.54 kB | 2.54 kB | 2.54 kB | mean | 272 |
| <a id="in-bytes-later-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 50.1 kB | 50.1 kB | 50.1 kB | mean | 77 |
| <a id="in-bytes-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 42.8 kB | 42.8 kB | 42.8 kB | mean | 77 |
| <a id="in-bytes-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 7.37 kB | 7.37 kB | 7.37 kB | mean | 77 |
| <a id="kits-used-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>kits-used | 3.36 | 3.36 | 3.36 | mean | 77 |
| <a id="rounds-attempts-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online | 3.43 | 3.43 | 3.43 | mean | 77 |
| <a id="rounds-online-p90-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 4.2 | 3 | 12 | p90 | 77 |
| <a id="store-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>store-pool | 494 kB | 494 kB | 494 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>test-rate | 0.596 | 0.596 | 0.596 | mean | 136 |
| <a id="verify-bytes-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>verify-time | 99.9 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>wall | 130 ms | 130 ms | 130 ms | median | 77 |
| <a id="wall-keygen-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.96 s | 2.96 s | 2.96 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>wall-offline | 106 ms | 106 ms | 106 ms | median | 77 |
| <a id="wall-online-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>wall-online | 23.3 ms | 23.3 ms | 23.3 ms | median | 77 |
| <a id="wall-online-p90-t67-n100-f33-batch68-kits272-batches2-slots17-chain3-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 37.9 ms | 19.9 ms | 89.1 ms | p90 | 77 |

<a id="t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 68, kits = 272, batches = 4, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.515 | 0.515 | 0.515 | mean | 272 |
| <a id="attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.94 | 1.94 | 1.94 | mean | 140 |
| <a id="bodies-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.94 | 1.94 | 1.94 | mean | 140 |
| <a id="bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 24.8 kB | 24.8 kB | 24.8 kB | mean | 272 |
| <a id="bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 1.33 kB | 1.33 kB | 1.33 kB | mean | 272 |
| <a id="bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 61.9 kB | 61.9 kB | 61.9 kB | mean | 140 |
| <a id="bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 50.8 kB | 50.8 kB | 50.8 kB | mean | 140 |
| <a id="bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 11.1 kB | 11.1 kB | 11.1 kB | mean | 140 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 4.29 MB | 4.29 MB | 4.29 MB | mean | 140 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 4.14 MB | 4.14 MB | 4.14 MB | mean | 140 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 154 kB | 154 kB | 154 kB | mean | 140 |
| <a id="cpu-coordinator-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 87.6 ms | 87.6 ms | 87.6 ms | median | 140 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.1 s | 1.1 s | 1.1 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 80.8 ms | 80.8 ms | 80.8 ms | median | 140 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 6.84 ms | 6.84 ms | 6.84 ms | median | 140 |
| <a id="cpu-party-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 35 ms | 35 ms | 35 ms | median | 140 |
| <a id="cpu-party-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.73 s | 1.73 s | 1.73 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 32 ms | 32 ms | 32 ms | median | 140 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.68 s | 1.68 s | 1.68 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 27.6 ms | 27.6 ms | 27.6 ms | median | 140 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 6.65 ms | 6.65 ms | 6.65 ms | median | 140 |
| <a id="cpu-party-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 28.5 ms | 28.5 ms | 28.5 ms | median | 140 |
| <a id="cpu-party-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 7.34 ms | 7.34 ms | 7.34 ms | median | 140 |
| <a id="format-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.952 | 0.952 | 0.952 | mean | 147 |
| <a id="in-bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 272 |
| <a id="in-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 2.54 kB | 2.54 kB | 2.54 kB | mean | 272 |
| <a id="in-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 46.4 kB | 46.4 kB | 46.4 kB | mean | 140 |
| <a id="in-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 42.1 kB | 42.1 kB | 42.1 kB | mean | 140 |
| <a id="in-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 4.35 kB | 4.35 kB | 4.35 kB | mean | 140 |
| <a id="kits-used-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.94 | 1.94 | 1.94 | mean | 140 |
| <a id="rounds-attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.83 | 5.83 | 5.83 | mean | 140 |
| <a id="rounds-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online-p90 | 12 | 3 | 27 | p90 | 140 |
| <a id="store-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 494 kB | 494 kB | 494 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.54 | 0.54 | 0.54 | mean | 272 |
| <a id="verify-bytes-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 100 µs | 100 µs | 100 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall | 125 ms | 125 ms | 125 ms | median | 140 |
| <a id="wall-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 2.87 s | 2.87 s | 2.87 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 111 ms | 111 ms | 111 ms | median | 140 |
| <a id="wall-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 14.5 ms | 14.5 ms | 14.5 ms | median | 140 |
| <a id="wall-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online-p90 | 28.9 ms | 7.33 ms | 64.1 ms | p90 | 140 |

<a id="t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 68, kits = 272, batches = 4, slots = 17, chain = 0, keys = 3, circuits = deep, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>accept | 0.577 | 0.577 | 0.577 | mean | 272 |
| <a id="attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>attempts | 1.73 | 1.73 | 1.73 | mean | 157 |
| <a id="bodies-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bodies | 1.73 | 1.73 | 1.73 | mean | 157 |
| <a id="bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-attempt | 19.5 kB | 19.5 kB | 19.5 kB | mean | 272 |
| <a id="bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-keygen | 973 kB | 973 kB | 973 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-kit | 1.33 kB | 1.33 kB | 1.33 kB | mean | 272 |
| <a id="bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-later | 45.9 kB | 45.9 kB | 45.9 kB | mean | 157 |
| <a id="bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-offline | 36.1 kB | 36.1 kB | 36.1 kB | mean | 157 |
| <a id="bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>bytes-online | 9.88 kB | 9.88 kB | 9.88 kB | mean | 157 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 127 MB | 127 MB | 127 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-later | 3.83 MB | 3.83 MB | 3.83 MB | mean | 157 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 3.69 MB | 3.69 MB | 3.69 MB | mean | 157 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>coordinator-bytes-online | 137 kB | 137 kB | 137 kB | mean | 157 |
| <a id="cpu-coordinator-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator | 92.7 ms | 92.7 ms | 92.7 ms | median | 157 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.04 s | 1.04 s | 1.04 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 86.9 ms | 86.9 ms | 86.9 ms | median | 157 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-coordinator-online | 5.84 ms | 5.84 ms | 5.84 ms | median | 157 |
| <a id="cpu-party-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party | 33.2 ms | 33.2 ms | 33.2 ms | median | 157 |
| <a id="cpu-party-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.75 s | 1.75 s | 1.75 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean | 30.7 ms | 30.7 ms | 30.7 ms | median | 157 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.71 s | 1.71 s | 1.71 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 26.8 ms | 26.8 ms | 26.8 ms | median | 157 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-mean-online | 5.89 ms | 5.89 ms | 5.89 ms | median | 157 |
| <a id="cpu-party-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-offline | 27.1 ms | 27.1 ms | 27.1 ms | median | 157 |
| <a id="cpu-party-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>cpu-party-online | 6.39 ms | 6.39 ms | 6.39 ms | median | 157 |
| <a id="format-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>format-rate | 0.963 | 0.963 | 0.963 | mean | 163 |
| <a id="in-bytes-attempt-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-attempt | 19.1 kB | 19.1 kB | 19.1 kB | mean | 272 |
| <a id="in-bytes-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.28 MB | 1.28 MB | 1.28 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-kit | 2.54 kB | 2.54 kB | 2.54 kB | mean | 272 |
| <a id="in-bytes-later-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-later | 41.4 kB | 41.4 kB | 41.4 kB | mean | 157 |
| <a id="in-bytes-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-offline | 37.6 kB | 37.6 kB | 37.6 kB | mean | 157 |
| <a id="in-bytes-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>in-bytes-online | 3.88 kB | 3.88 kB | 3.88 kB | mean | 157 |
| <a id="kits-used-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>kits-used | 1.73 | 1.73 | 1.73 | mean | 157 |
| <a id="rounds-attempts-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>rounds-attempts | 76 | 76 | 76 | mean | 4 |
| <a id="rounds-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>rounds-keygen | 54 | 54 | 54 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online | 5.2 | 5.2 | 5.2 | mean | 157 |
| <a id="rounds-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>rounds-online-p90 | 9 | 3 | 21 | p90 | 157 |
| <a id="store-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>store | 223 kB | 223 kB | 223 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>store-pool | 494 kB | 494 kB | 494 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>test-rate | 0.599 | 0.599 | 0.599 | mean | 272 |
| <a id="verify-bytes-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>verify-time | 99.3 µs | 99.2 µs | 99.4 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>wall | 128 ms | 128 ms | 128 ms | median | 157 |
| <a id="wall-keygen-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>wall-keygen | 2.84 s | 2.84 s | 2.84 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>wall-offline | 115 ms | 115 ms | 115 ms | median | 157 |
| <a id="wall-online-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>wall-online | 12.4 ms | 12.4 ms | 12.4 ms | median | 157 |
| <a id="wall-online-p90-t67-n100-f33-batch68-kits272-batches4-slots17-chain0-keys3-circuits-deep-keygen-run"></a>wall-online-p90 | 21.1 ms | 7.13 ms | 78.5 ms | p90 | 157 |

<a id="t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>

## t = 67, n = 100, f = 33, batch = 8, kits = 68, batches = 8, slots = 17, chain = 0, keys = 2, circuits = deep, keygen = run

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>accept | 0.562 | 0.562 | 0.562 | mean | 64 |
| <a id="attempts-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>attempts | 1.78 | 1.78 | 1.78 | mean | 36 |
| <a id="bodies-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bodies | 1.78 | 1.78 | 1.78 | mean | 36 |
| <a id="bytes-attempt-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-attempt | 47.5 kB | 47.5 kB | 47.5 kB | mean | 64 |
| <a id="bytes-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-keygen | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="bytes-kit-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-kit | 4.19 kB | 4.19 kB | 4.19 kB | mean | 68 |
| <a id="bytes-later-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-later | 102 kB | 102 kB | 102 kB | mean | 36 |
| <a id="bytes-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-offline | 91.8 kB | 91.8 kB | 91.8 kB | mean | 36 |
| <a id="bytes-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>bytes-online | 10.1 kB | 10.1 kB | 10.1 kB | mean | 36 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-keygen | 121 MB | 121 MB | 121 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-later | 9.82 MB | 9.82 MB | 9.82 MB | mean | 36 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-offline | 9.68 MB | 9.68 MB | 9.68 MB | mean | 36 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>coordinator-bytes-online | 141 kB | 141 kB | 141 kB | mean | 36 |
| <a id="cpu-coordinator-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator | 206 ms | 206 ms | 206 ms | median | 36 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-keygen | 1.19 s | 1.19 s | 1.19 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-offline | 194 ms | 194 ms | 194 ms | median | 36 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-coordinator-online | 12.1 ms | 12.1 ms | 12.1 ms | median | 36 |
| <a id="cpu-party-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party | 130 ms | 130 ms | 130 ms | median | 36 |
| <a id="cpu-party-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-keygen | 1.75 s | 1.75 s | 1.75 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean | 124 ms | 124 ms | 124 ms | median | 36 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-keygen | 1.7 s | 1.7 s | 1.7 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-offline | 120 ms | 120 ms | 120 ms | median | 36 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-mean-online | 6.14 ms | 6.14 ms | 6.14 ms | median | 36 |
| <a id="cpu-party-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-offline | 127 ms | 127 ms | 127 ms | median | 36 |
| <a id="cpu-party-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>cpu-party-online | 7.94 ms | 7.94 ms | 7.94 ms | median | 36 |
| <a id="format-rate-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>format-rate | 0.923 | 0.923 | 0.923 | mean | 39 |
| <a id="in-bytes-attempt-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-attempt | 45.7 kB | 45.7 kB | 45.7 kB | mean | 64 |
| <a id="in-bytes-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-keygen | 1.21 MB | 1.21 MB | 1.21 MB | mean | 1 |
| <a id="in-bytes-kit-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-kit | 8.91 kB | 8.91 kB | 8.91 kB | mean | 68 |
| <a id="in-bytes-later-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-later | 102 kB | 102 kB | 102 kB | mean | 36 |
| <a id="in-bytes-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-offline | 98.1 kB | 98.1 kB | 98.1 kB | mean | 36 |
| <a id="in-bytes-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>in-bytes-online | 3.98 kB | 3.98 kB | 3.98 kB | mean | 36 |
| <a id="kits-used-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>kits-used | 1.78 | 1.78 | 1.78 | mean | 36 |
| <a id="rounds-attempts-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-attempts | 75 | 75 | 75 | mean | 8 |
| <a id="rounds-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-keygen | 51 | 51 | 51 | mean | 1 |
| <a id="rounds-kits-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-kits | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>rounds-online | 5.33 | 5.33 | 5.33 | mean | 36 |
| <a id="store-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>store-pool | 67.4 kB | 67.4 kB | 67.4 kB | mean | 1 |
| <a id="test-rate-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>test-rate | 0.609 | 0.609 | 0.609 | mean | 64 |
| <a id="verify-bytes-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>verify-time | 99.4 µs | 99.2 µs | 99.5 µs | median | 1984 |
| <a id="wall-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall | 364 ms | 364 ms | 364 ms | median | 36 |
| <a id="wall-keygen-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-keygen | 3.08 s | 3.08 s | 3.08 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-offline | 343 ms | 343 ms | 343 ms | median | 36 |
| <a id="wall-online-t67-n100-f33-batch8-kits68-batches8-slots17-chain0-keys2-circuits-deep-keygen-run"></a>wall-online | 21.5 ms | 21.5 ms | 21.5 ms | median | 36 |
