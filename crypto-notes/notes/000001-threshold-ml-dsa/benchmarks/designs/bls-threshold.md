# Measured costs: threshold BLS

Not post-quantum. Key generation tolerates N - T corrupt parties, and its rows are listed under that f. The rows of the chain crates use dealt keys. See the [page](../../ideas/ground/yardsticks.md), [yardsticks](../../code/yardsticks), [chain-sim](../../commonware/sim), [chain-scheme](../../commonware/scheme), [chain-seeded](../../commonware/seeded).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh yardsticks 2-of-3 3-of-5 7-of-10 17-of-25` | measured, 4 | `3d415c4da0ff` |  |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 17-of-25 7-of-10 3-of-4` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-scheme` | measured, 4 | `1c7a04e568df` |  |
| <a id="run-5"></a>5 | `taskset -c 0-3 bash code/bench.sh chain-seeded` | measured, 4 | `a07d1bf9d660` (changed since) |  |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 17-of-25 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=1000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=100000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 43-of-64` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=bls-threshold` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-12"></a>12 | `taskset -c 0-3 bash code/bench.sh yardsticks 67-of-100` | measured, 4 | `3d415c4da0ff` |  |

<a id="t2-n3-f1-variant-min-pk"></a>

## t = 2, n = 3, f = 1, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t2-n3-f1-variant-min-pk"></a>bytes-keygen | 712 B | 712 B | 712 B | mean | 7 |
| <a id="bytes-later-t2-n3-f1-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t2-n3-f1-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-keygen | 4.27 kB | 4.27 kB | 4.27 kB | mean | 7 |
| <a id="coordinator-bytes-later-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-later | 64 B | 64 B | 64 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-pk"></a>cpu-coordinator | 1.63 ms | 1.63 ms | 1.63 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-variant-min-pk"></a>cpu-coordinator-keygen | 1.61 ms | 1.61 ms | 1.61 ms | median | 7 |
| <a id="cpu-coordinator-online-t2-n3-f1-variant-min-pk"></a>cpu-coordinator-online | 1.63 ms | 1.63 ms | 1.63 ms | median | 350 |
| <a id="cpu-party-t2-n3-f1-variant-min-pk"></a>cpu-party | 393 µs | 390 µs | 393 µs | median | 350 |
| <a id="cpu-party-keygen-t2-n3-f1-variant-min-pk"></a>cpu-party-keygen | 2.37 ms | 2.36 ms | 2.38 ms | median | 7 |
| <a id="cpu-party-mean-t2-n3-f1-variant-min-pk"></a>cpu-party-mean | 387 µs | 385 µs | 387 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-variant-min-pk"></a>cpu-party-mean-keygen | 2.25 ms | 2.24 ms | 2.26 ms | median | 7 |
| <a id="cpu-party-mean-online-t2-n3-f1-variant-min-pk"></a>cpu-party-mean-online | 387 µs | 385 µs | 387 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-variant-min-pk"></a>cpu-party-online | 393 µs | 390 µs | 393 µs | median | 350 |
| <a id="in-bytes-keygen-t2-n3-f1-variant-min-pk"></a>in-bytes-keygen | 1.42 kB | 1.42 kB | 1.42 kB | mean | 7 |
| <a id="in-bytes-later-t2-n3-f1-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t2-n3-f1-variant-min-pk"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="rounds-online-t2-n3-f1-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-variant-min-pk"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-variant-min-pk"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-variant-min-pk"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-pk"></a>verify-time | 1.14 ms | 1.14 ms | 1.14 ms | median | 248 |
| <a id="wall-t2-n3-f1-variant-min-pk"></a>wall | 2.02 ms | 2.02 ms | 2.02 ms | median | 350 |
| <a id="wall-first-t2-n3-f1-variant-min-pk"></a>wall-first | 2.05 ms | 2.04 ms | 2.05 ms | median | 7 |
| <a id="wall-keygen-t2-n3-f1-variant-min-pk"></a>wall-keygen | 4.43 ms | 4.41 ms | 4.45 ms | median | 7 |
| <a id="wall-online-t2-n3-f1-variant-min-pk"></a>wall-online | 2.02 ms | 2.02 ms | 2.02 ms | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-variant-min-pk"></a>wall-online-p90 | 2.04 ms | 2.02 ms | 2.07 ms | p90 | 350 |

<a id="t2-n3-f1-variant-min-sig"></a>

## t = 2, n = 3, f = 1, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t2-n3-f1-variant-min-sig"></a>bytes-keygen | 904 B | 904 B | 904 B | mean | 7 |
| <a id="bytes-later-t2-n3-f1-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t2-n3-f1-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-keygen | 5.23 kB | 5.23 kB | 5.23 kB | mean | 7 |
| <a id="coordinator-bytes-later-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-later | 64 B | 64 B | 64 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-sig"></a>cpu-coordinator | 1.23 ms | 1.23 ms | 1.23 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-variant-min-sig"></a>cpu-coordinator-keygen | 2.78 ms | 2.77 ms | 2.8 ms | median | 7 |
| <a id="cpu-coordinator-online-t2-n3-f1-variant-min-sig"></a>cpu-coordinator-online | 1.23 ms | 1.23 ms | 1.23 ms | median | 350 |
| <a id="cpu-party-t2-n3-f1-variant-min-sig"></a>cpu-party | 165 µs | 165 µs | 166 µs | median | 350 |
| <a id="cpu-party-keygen-t2-n3-f1-variant-min-sig"></a>cpu-party-keygen | 3.74 ms | 3.73 ms | 3.75 ms | median | 7 |
| <a id="cpu-party-mean-t2-n3-f1-variant-min-sig"></a>cpu-party-mean | 163 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-variant-min-sig"></a>cpu-party-mean-keygen | 3.52 ms | 3.52 ms | 3.53 ms | median | 7 |
| <a id="cpu-party-mean-online-t2-n3-f1-variant-min-sig"></a>cpu-party-mean-online | 163 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-variant-min-sig"></a>cpu-party-online | 165 µs | 165 µs | 166 µs | median | 350 |
| <a id="in-bytes-keygen-t2-n3-f1-variant-min-sig"></a>in-bytes-keygen | 1.81 kB | 1.81 kB | 1.81 kB | mean | 7 |
| <a id="in-bytes-later-t2-n3-f1-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t2-n3-f1-variant-min-sig"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="rounds-online-t2-n3-f1-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-variant-min-sig"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-variant-min-sig"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-variant-min-sig"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-sig"></a>verify-time | 1.01 ms | 1.01 ms | 1.01 ms | median | 248 |
| <a id="wall-t2-n3-f1-variant-min-sig"></a>wall | 1.4 ms | 1.4 ms | 1.4 ms | median | 350 |
| <a id="wall-first-t2-n3-f1-variant-min-sig"></a>wall-first | 1.42 ms | 1.41 ms | 1.42 ms | median | 7 |
| <a id="wall-keygen-t2-n3-f1-variant-min-sig"></a>wall-keygen | 7.28 ms | 7.26 ms | 7.3 ms | median | 7 |
| <a id="wall-online-t2-n3-f1-variant-min-sig"></a>wall-online | 1.4 ms | 1.4 ms | 1.4 ms | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-variant-min-sig"></a>wall-online-p90 | 1.41 ms | 1.4 ms | 1.44 ms | p90 | 350 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.76 | 9.75 | 9.76 | median | 294 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.759 | 0.757 | 0.76 | median | 294 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 1.84 kB | 1.84 kB | 1.84 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 828 B | 827 B | 829 B | median | 294 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 504 B | 503 B | 504 B | median | 294 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 509 B | 509 B | 510 B | median | 294 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.681 | 0.68 | 0.681 | median | 294 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.23 ms | 3.22 ms | 3.23 ms | median | 294 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.988 | 0.988 | 0.989 | median | 294 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.01 | 1.01 | 1.02 | median | 294 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 2.34 kB | 2.34 kB | 2.34 kB | median | 294 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 154 ms | 154 ms | 154 ms | median | 294 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 294 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.58 | 9.57 | 9.58 | median | 287 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.994 | 0.993 | 0.994 | median | 287 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 76.3 kB | 76.2 kB | 76.3 kB | median | 287 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 75.2 kB | 75.2 kB | 75.3 kB | median | 287 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 505 B | 504 B | 505 B | median | 287 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 511 B | 510 B | 511 B | median | 287 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.694 | 0.694 | 0.695 | median | 287 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.41 ms | 3.4 ms | 3.41 ms | median | 287 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.99 | 0.99 | 0.99 | median | 287 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 287 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 76.8 kB | 76.7 kB | 76.8 kB | median | 287 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 156 ms | 156 ms | 156 ms | median | 287 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 287 |

<a id="t3-n4-f1-group-costs"></a>

## t = 3, n = 4, f = 1, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t3-n4-f1-group-costs"></a>cost-assemble | 218 µs | 218 µs | 218 µs | median | 1 |
| <a id="cost-check-t3-n4-f1-group-costs"></a>cost-check | 922 µs | 922 µs | 922 µs | median | 1 |
| <a id="cost-form-t3-n4-f1-group-costs"></a>cost-form | 1.08 ms | 1.08 ms | 1.08 ms | median | 1 |
| <a id="cost-form-vote-t3-n4-f1-group-costs"></a>cost-form-vote | 61.1 µs | 61.1 µs | 61.1 µs | median | 1 |
| <a id="cost-hash-t3-n4-f1-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t3-n4-f1-group-costs"></a>cost-later-check | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-later-form-t3-n4-f1-group-costs"></a>cost-later-form | 1.08 ms | 1.08 ms | 1.08 ms | median | 1 |
| <a id="cost-later-form-vote-t3-n4-f1-group-costs"></a>cost-later-form-vote | 64.4 µs | 64.4 µs | 64.4 µs | median | 1 |
| <a id="cost-sign-t3-n4-f1-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t3-n4-f1-group-costs"></a>cost-single | 924 µs | 924 µs | 924 µs | median | 1 |
| <a id="cost-vote-t3-n4-f1-group-costs"></a>cost-vote | 147 µs | 147 µs | 147 µs | median | 1 |
| <a id="cost-votes-t3-n4-f1-group-costs"></a>cost-votes | 1.01 ms | 1.01 ms | 1.01 ms | median | 1 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads1"></a>verify-time | 922 µs | 922 µs | 924 µs | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 1.27 ms | 1.27 ms | 1.28 ms | median | 124 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads4"></a>verify-time | 921 µs | 920 µs | 922 µs | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.17 ms | 1.17 ms | 1.18 ms | median | 248 |

<a id="t3-n4-f1-library-commonware-keys-cached"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-commonware-keys-cached"></a>cpu-verify-vote | 921 µs | 920 µs | 923 µs | median | 248 |

<a id="t3-n4-f1-library-commonware-seed-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 1.95 ms | 1.94 ms | 1.95 ms | median | 124 |

<a id="t3-n4-f1-library-commonware-seed-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.13 ms | 1.12 ms | 1.13 ms | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 1.4 ms | 1.39 ms | 1.4 ms | median | 124 |

<a id="t3-n4-f1-library-commonware-seed-keys-cached"></a>

## t = 3, n = 4, f = 1, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |

<a id="t3-n4-f1-variant-simplex-seed-keys-cached"></a>

## t = 3, n = 4, f = 1, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t3-n4-f1-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 1.94 ms | 1.94 ms | 1.94 ms | median | 31 |
| <a id="cpu-form-notarization-t3-n4-f1-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 1.94 ms | 1.94 ms | 1.94 ms | median | 31 |
| <a id="cpu-view-t3-n4-f1-variant-simplex-seed-keys-cached"></a>cpu-view | 4.5 ms | 4.49 ms | 4.5 ms | median | 31 |
| <a id="verify-time-t3-n4-f1-variant-simplex-seed-keys-cached"></a>verify-time | 1.24 ms | 1.24 ms | 1.25 ms | median | 31 |

<a id="t3-n4-f1-library-commonware"></a>

## t = 3, n = 4, f = 1, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-commonware"></a>cpu-assemble | 220 µs | 220 µs | 220 µs | median | 992 |
| <a id="cpu-sign-vote-t3-n4-f1-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t3-n4-f1-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t3-n4-f1-library-commonware-seed"></a>

## t = 3, n = 4, f = 1, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-commonware-seed"></a>cpu-assemble | 438 µs | 437 µs | 438 µs | median | 496 |
| <a id="cpu-sign-vote-t3-n4-f1-library-commonware-seed"></a>cpu-sign-vote | 310 µs | 310 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t3-n4-f1-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t3-n4-f1-variant-simplex-seed"></a>

## t = 3, n = 4, f = 1, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t3-n4-f1-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 186 |
| <a id="vote-bytes-t3-n4-f1-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t3-n5-f2-variant-min-pk"></a>

## t = 3, n = 5, f = 2, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t3-n5-f2-variant-min-pk"></a>bytes-keygen | 1.13 kB | 1.13 kB | 1.13 kB | mean | 7 |
| <a id="bytes-later-t3-n5-f2-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t3-n5-f2-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-keygen | 15.4 kB | 15.4 kB | 15.4 kB | mean | 7 |
| <a id="coordinator-bytes-later-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-pk"></a>cpu-coordinator | 1.77 ms | 1.76 ms | 1.77 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-variant-min-pk"></a>cpu-coordinator-keygen | 3.06 ms | 3.06 ms | 3.07 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-variant-min-pk"></a>cpu-coordinator-online | 1.77 ms | 1.76 ms | 1.77 ms | median | 350 |
| <a id="cpu-party-t3-n5-f2-variant-min-pk"></a>cpu-party | 390 µs | 389 µs | 391 µs | median | 350 |
| <a id="cpu-party-keygen-t3-n5-f2-variant-min-pk"></a>cpu-party-keygen | 4.22 ms | 4.21 ms | 4.23 ms | median | 7 |
| <a id="cpu-party-mean-t3-n5-f2-variant-min-pk"></a>cpu-party-mean | 383 µs | 383 µs | 384 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-variant-min-pk"></a>cpu-party-mean-keygen | 3.97 ms | 3.95 ms | 3.98 ms | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-variant-min-pk"></a>cpu-party-mean-online | 383 µs | 383 µs | 384 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-variant-min-pk"></a>cpu-party-online | 390 µs | 389 µs | 391 µs | median | 350 |
| <a id="in-bytes-keygen-t3-n5-f2-variant-min-pk"></a>in-bytes-keygen | 3.12 kB | 3.12 kB | 3.12 kB | mean | 7 |
| <a id="in-bytes-later-t3-n5-f2-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t3-n5-f2-variant-min-pk"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="rounds-online-t3-n5-f2-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-variant-min-pk"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-variant-min-pk"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-variant-min-pk"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-pk"></a>verify-time | 1.14 ms | 1.14 ms | 1.14 ms | median | 248 |
| <a id="wall-t3-n5-f2-variant-min-pk"></a>wall | 2.16 ms | 2.16 ms | 2.16 ms | median | 350 |
| <a id="wall-first-t3-n5-f2-variant-min-pk"></a>wall-first | 2.18 ms | 2.17 ms | 2.18 ms | median | 7 |
| <a id="wall-keygen-t3-n5-f2-variant-min-pk"></a>wall-keygen | 7.81 ms | 7.81 ms | 7.85 ms | median | 7 |
| <a id="wall-online-t3-n5-f2-variant-min-pk"></a>wall-online | 2.16 ms | 2.16 ms | 2.16 ms | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-variant-min-pk"></a>wall-online-p90 | 2.17 ms | 2.16 ms | 2.22 ms | p90 | 350 |

<a id="t3-n5-f2-variant-min-sig"></a>

## t = 3, n = 5, f = 2, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t3-n5-f2-variant-min-sig"></a>bytes-keygen | 1.42 kB | 1.42 kB | 1.42 kB | mean | 7 |
| <a id="bytes-later-t3-n5-f2-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t3-n5-f2-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-keygen | 19.3 kB | 19.3 kB | 19.3 kB | mean | 7 |
| <a id="coordinator-bytes-later-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-sig"></a>cpu-coordinator | 1.29 ms | 1.29 ms | 1.29 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-variant-min-sig"></a>cpu-coordinator-keygen | 5.3 ms | 5.29 ms | 5.3 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-variant-min-sig"></a>cpu-coordinator-online | 1.29 ms | 1.29 ms | 1.29 ms | median | 350 |
| <a id="cpu-party-t3-n5-f2-variant-min-sig"></a>cpu-party | 167 µs | 166 µs | 168 µs | median | 350 |
| <a id="cpu-party-keygen-t3-n5-f2-variant-min-sig"></a>cpu-party-keygen | 6.67 ms | 6.63 ms | 6.69 ms | median | 7 |
| <a id="cpu-party-mean-t3-n5-f2-variant-min-sig"></a>cpu-party-mean | 162 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-variant-min-sig"></a>cpu-party-mean-keygen | 6.24 ms | 6.23 ms | 6.25 ms | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-variant-min-sig"></a>cpu-party-mean-online | 162 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-variant-min-sig"></a>cpu-party-online | 167 µs | 166 µs | 168 µs | median | 350 |
| <a id="in-bytes-keygen-t3-n5-f2-variant-min-sig"></a>in-bytes-keygen | 3.9 kB | 3.9 kB | 3.9 kB | mean | 7 |
| <a id="in-bytes-later-t3-n5-f2-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t3-n5-f2-variant-min-sig"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="rounds-online-t3-n5-f2-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-variant-min-sig"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-variant-min-sig"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-variant-min-sig"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-sig"></a>verify-time | 1.01 ms | 1.01 ms | 1.01 ms | median | 248 |
| <a id="wall-t3-n5-f2-variant-min-sig"></a>wall | 1.46 ms | 1.46 ms | 1.46 ms | median | 350 |
| <a id="wall-first-t3-n5-f2-variant-min-sig"></a>wall-first | 1.53 ms | 1.52 ms | 1.53 ms | median | 7 |
| <a id="wall-keygen-t3-n5-f2-variant-min-sig"></a>wall-keygen | 12.9 ms | 12.9 ms | 12.9 ms | median | 7 |
| <a id="wall-online-t3-n5-f2-variant-min-sig"></a>wall-online | 1.46 ms | 1.46 ms | 1.46 ms | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-variant-min-sig"></a>wall-online-p90 | 1.47 ms | 1.46 ms | 1.55 ms | p90 | 350 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.6 | 9.6 | 9.6 | median | 288 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.7 | 0.7 | 0.701 | median | 288 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 4.04 kB | 4.04 kB | 4.04 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 999 B | 999 B | 999 B | median | 288 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.51 kB | 1.51 kB | 1.51 kB | median | 288 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.53 kB | 1.53 kB | 1.53 kB | median | 288 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.653 | 0.652 | 0.653 | median | 288 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 4.48 ms | 4.48 ms | 4.49 ms | median | 288 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.98 | 0.979 | 0.98 | median | 288 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 288 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 5.49 kB | 5.49 kB | 5.49 kB | median | 288 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 156 ms | 156 ms | 156 ms | median | 288 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 288 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.07 | 9.07 | 9.07 | median | 273 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.971 | 0.971 | 0.971 | median | 273 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 92.5 kB | 92.5 kB | 92.5 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 89.4 kB | 89.4 kB | 89.4 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.51 kB | 1.51 kB | 1.51 kB | median | 273 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.53 kB | 1.53 kB | 1.53 kB | median | 273 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.661 | 0.661 | 0.661 | median | 273 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 4.7 ms | 4.7 ms | 4.7 ms | median | 273 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.986 | 0.986 | 0.986 | median | 273 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 273 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 93.9 kB | 93.9 kB | 93.9 kB | median | 273 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 162 ms | 162 ms | 162 ms | median | 273 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 163 ms | 163 ms | 163 ms | median | 273 |

<a id="t7-n10-f3-group-costs"></a>

## t = 7, n = 10, f = 3, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t7-n10-f3-group-costs"></a>cost-assemble | 387 µs | 387 µs | 387 µs | median | 1 |
| <a id="cost-check-t7-n10-f3-group-costs"></a>cost-check | 921 µs | 921 µs | 921 µs | median | 1 |
| <a id="cost-form-t7-n10-f3-group-costs"></a>cost-form | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-vote-t7-n10-f3-group-costs"></a>cost-form-vote | 64.4 µs | 64.4 µs | 64.4 µs | median | 1 |
| <a id="cost-hash-t7-n10-f3-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t7-n10-f3-group-costs"></a>cost-later-check | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-later-form-t7-n10-f3-group-costs"></a>cost-later-form | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-vote-t7-n10-f3-group-costs"></a>cost-later-form-vote | 64.7 µs | 64.7 µs | 64.7 µs | median | 1 |
| <a id="cost-sign-t7-n10-f3-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t7-n10-f3-group-costs"></a>cost-single | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-vote-t7-n10-f3-group-costs"></a>cost-vote | 148 µs | 148 µs | 148 µs | median | 1 |
| <a id="cost-votes-t7-n10-f3-group-costs"></a>cost-votes | 1.01 ms | 1.01 ms | 1.01 ms | median | 1 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads1"></a>verify-time | 923 µs | 922 µs | 925 µs | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 1.7 ms | 1.7 ms | 1.71 ms | median | 124 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads4"></a>verify-time | 924 µs | 923 µs | 925 µs | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.29 ms | 1.28 ms | 1.29 ms | median | 124 |

<a id="t7-n10-f3-library-commonware-keys-cached"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-commonware-keys-cached"></a>cpu-verify-vote | 922 µs | 921 µs | 923 µs | median | 248 |

<a id="t7-n10-f3-library-commonware-seed-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 2.8 ms | 2.8 ms | 2.8 ms | median | 62 |

<a id="t7-n10-f3-library-commonware-seed-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.18 ms | 1.13 ms | 1.18 ms | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 1.65 ms | 1.65 ms | 1.68 ms | median | 124 |

<a id="t7-n10-f3-library-commonware-seed-keys-cached"></a>

## t = 7, n = 10, f = 3, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |

<a id="t7-n10-f3-variant-simplex-seed-keys-cached"></a>

## t = 7, n = 10, f = 3, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t7-n10-f3-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 2.79 ms | 2.79 ms | 2.8 ms | median | 31 |
| <a id="cpu-form-notarization-t7-n10-f3-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 2.79 ms | 2.79 ms | 2.8 ms | median | 31 |
| <a id="cpu-view-t7-n10-f3-variant-simplex-seed-keys-cached"></a>cpu-view | 6.21 ms | 6.2 ms | 6.21 ms | median | 31 |
| <a id="verify-time-t7-n10-f3-variant-simplex-seed-keys-cached"></a>verify-time | 1.24 ms | 1.24 ms | 1.25 ms | median | 31 |

<a id="t7-n10-f3-library-commonware"></a>

## t = 7, n = 10, f = 3, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-commonware"></a>cpu-assemble | 392 µs | 391 µs | 392 µs | median | 496 |
| <a id="cpu-sign-vote-t7-n10-f3-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t7-n10-f3-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t7-n10-f3-library-commonware-seed"></a>

## t = 7, n = 10, f = 3, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-commonware-seed"></a>cpu-assemble | 779 µs | 778 µs | 780 µs | median | 248 |
| <a id="cpu-sign-vote-t7-n10-f3-library-commonware-seed"></a>cpu-sign-vote | 310 µs | 310 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t7-n10-f3-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t7-n10-f3-variant-min-pk"></a>

## t = 7, n = 10, f = 3, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f3-variant-min-pk"></a>bytes-keygen | 2.42 kB | 2.42 kB | 2.42 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-variant-min-pk"></a>coordinator-bytes-keygen | 132 kB | 132 kB | 132 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-variant-min-pk"></a>cpu-coordinator-keygen | 11.1 ms | 11.1 ms | 11.1 ms | median | 7 |
| <a id="cpu-party-keygen-t7-n10-f3-variant-min-pk"></a>cpu-party-keygen | 15.2 ms | 15.2 ms | 15.2 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-variant-min-pk"></a>cpu-party-mean-keygen | 14.8 ms | 14.8 ms | 14.8 ms | median | 7 |
| <a id="in-bytes-keygen-t7-n10-f3-variant-min-pk"></a>in-bytes-keygen | 13.3 kB | 13.3 kB | 13.3 kB | mean | 7 |
| <a id="rounds-keygen-t7-n10-f3-variant-min-pk"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t7-n10-f3-variant-min-pk"></a>wall-keygen | 27.3 ms | 27.2 ms | 27.3 ms | median | 7 |

<a id="t7-n10-f3-variant-min-sig"></a>

## t = 7, n = 10, f = 3, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f3-variant-min-sig"></a>bytes-keygen | 3.09 kB | 3.09 kB | 3.09 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-variant-min-sig"></a>coordinator-bytes-keygen | 177 kB | 177 kB | 177 kB | mean | 7 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-variant-min-sig"></a>cpu-coordinator-keygen | 18.9 ms | 18.9 ms | 18.9 ms | median | 7 |
| <a id="cpu-party-keygen-t7-n10-f3-variant-min-sig"></a>cpu-party-keygen | 23.9 ms | 23.9 ms | 24 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-variant-min-sig"></a>cpu-party-mean-keygen | 23.3 ms | 23.3 ms | 23.3 ms | median | 7 |
| <a id="in-bytes-keygen-t7-n10-f3-variant-min-sig"></a>in-bytes-keygen | 17.8 kB | 17.8 kB | 17.8 kB | mean | 7 |
| <a id="rounds-keygen-t7-n10-f3-variant-min-sig"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t7-n10-f3-variant-min-sig"></a>wall-keygen | 44.6 ms | 44.6 ms | 44.7 ms | median | 7 |

<a id="t7-n10-f3-variant-simplex-seed"></a>

## t = 7, n = 10, f = 3, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t7-n10-f3-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 434 |
| <a id="vote-bytes-t7-n10-f3-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t7-n10-f6-variant-min-pk"></a>

## t = 7, n = 10, f = 6, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t7-n10-f6-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t7-n10-f6-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-later-t7-n10-f6-variant-min-pk"></a>coordinator-bytes-later | 224 B | 224 B | 224 B | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-variant-min-pk"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-pk"></a>cpu-coordinator | 2.32 ms | 2.32 ms | 2.32 ms | median | 350 |
| <a id="cpu-coordinator-online-t7-n10-f6-variant-min-pk"></a>cpu-coordinator-online | 2.32 ms | 2.32 ms | 2.32 ms | median | 350 |
| <a id="cpu-party-t7-n10-f6-variant-min-pk"></a>cpu-party | 387 µs | 387 µs | 388 µs | median | 350 |
| <a id="cpu-party-mean-t7-n10-f6-variant-min-pk"></a>cpu-party-mean | 380 µs | 380 µs | 381 µs | median | 350 |
| <a id="cpu-party-mean-online-t7-n10-f6-variant-min-pk"></a>cpu-party-mean-online | 380 µs | 380 µs | 381 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-variant-min-pk"></a>cpu-party-online | 387 µs | 387 µs | 388 µs | median | 350 |
| <a id="in-bytes-later-t7-n10-f6-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t7-n10-f6-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-variant-min-pk"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-variant-min-pk"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-variant-min-pk"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-pk"></a>verify-time | 1.14 ms | 1.14 ms | 1.14 ms | median | 248 |
| <a id="wall-t7-n10-f6-variant-min-pk"></a>wall | 2.71 ms | 2.71 ms | 2.71 ms | median | 350 |
| <a id="wall-first-t7-n10-f6-variant-min-pk"></a>wall-first | 2.74 ms | 2.72 ms | 2.74 ms | median | 7 |
| <a id="wall-online-t7-n10-f6-variant-min-pk"></a>wall-online | 2.71 ms | 2.71 ms | 2.71 ms | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-variant-min-pk"></a>wall-online-p90 | 2.73 ms | 2.71 ms | 2.8 ms | p90 | 350 |

<a id="t7-n10-f6-variant-min-sig"></a>

## t = 7, n = 10, f = 6, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-later-t7-n10-f6-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t7-n10-f6-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-later-t7-n10-f6-variant-min-sig"></a>coordinator-bytes-later | 224 B | 224 B | 224 B | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-variant-min-sig"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-sig"></a>cpu-coordinator | 1.53 ms | 1.53 ms | 1.54 ms | median | 350 |
| <a id="cpu-coordinator-online-t7-n10-f6-variant-min-sig"></a>cpu-coordinator-online | 1.53 ms | 1.53 ms | 1.54 ms | median | 350 |
| <a id="cpu-party-t7-n10-f6-variant-min-sig"></a>cpu-party | 166 µs | 165 µs | 166 µs | median | 350 |
| <a id="cpu-party-mean-t7-n10-f6-variant-min-sig"></a>cpu-party-mean | 161 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-mean-online-t7-n10-f6-variant-min-sig"></a>cpu-party-mean-online | 161 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-variant-min-sig"></a>cpu-party-online | 166 µs | 165 µs | 166 µs | median | 350 |
| <a id="in-bytes-later-t7-n10-f6-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t7-n10-f6-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-variant-min-sig"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-variant-min-sig"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-variant-min-sig"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-sig"></a>verify-time | 1.01 ms | 1.01 ms | 1.01 ms | median | 248 |
| <a id="wall-t7-n10-f6-variant-min-sig"></a>wall | 1.71 ms | 1.71 ms | 1.71 ms | median | 350 |
| <a id="wall-first-t7-n10-f6-variant-min-sig"></a>wall-first | 1.73 ms | 1.72 ms | 1.74 ms | median | 7 |
| <a id="wall-online-t7-n10-f6-variant-min-sig"></a>wall-online | 1.71 ms | 1.71 ms | 1.71 ms | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-variant-min-sig"></a>wall-online-p90 | 1.72 ms | 1.71 ms | 1.78 ms | p90 | 350 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.36 | 9.35 | 9.36 | median | 282 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.663 | 0.663 | 0.663 | median | 282 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 9.16 kB | 9.16 kB | 9.17 kB | median | 282 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.06 kB | 1.06 kB | 1.06 kB | median | 282 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 4.03 kB | 4.03 kB | 4.03 kB | median | 282 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.08 kB | 4.07 kB | 4.08 kB | median | 282 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.626 | 0.626 | 0.626 | median | 282 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 7.73 ms | 7.73 ms | 7.73 ms | median | 282 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.96 | 0.96 | 0.96 | median | 282 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 282 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 13 kB | 13 kB | 13 kB | median | 282 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 160 ms | 160 ms | 160 ms | median | 282 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 161 ms | 161 ms | 161 ms | median | 282 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.05 | 8.05 | 8.05 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.952 | 0.952 | 0.952 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 104 kB | 104 kB | 104 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 95.5 kB | 95.5 kB | 95.5 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 4.03 kB | 4.03 kB | 4.03 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.08 kB | 4.08 kB | 4.08 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.634 | 0.634 | 0.634 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 8.03 ms | 8.03 ms | 8.03 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.975 | 0.975 | 0.975 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 107 kB | 107 kB | 107 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 178 ms | 178 ms | 178 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 243 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.61 | 1.61 | 1.61 | median | 306 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 0.961 | 0.959 | 0.963 | median | 306 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 151 kB | 151 kB | 151 kB | median | 306 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 306 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 4.64 kB | 4.64 kB | 4.64 kB | median | 306 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 4.7 kB | 4.7 kB | 4.7 kB | median | 306 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.653 | 0.648 | 0.661 | median | 306 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 9.93 ms | 9.93 ms | 9.93 ms | median | 306 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.975 | 0.975 | 0.975 | median | 306 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.891 | 0.842 | 0.92 | median | 306 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 155 kB | 155 kB | 155 kB | median | 306 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 306 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 178 ms | 178 ms | 178 ms | median | 306 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 306 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 8.55 s | 8.55 s | 8.55 s | median | 306 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 8 | 8 | 8 | median | 720 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.961 | 0.961 | 0.97 | median | 720 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 133 kB | 132 kB | 133 kB | median | 720 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 31.3 kB | 30.3 kB | 31.3 kB | median | 720 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.2 kB | median | 720 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 4.1 kB | 4.1 kB | 4.1 kB | median | 720 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 3.5 kB | 3.5 kB | 3.5 kB | median | 720 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.657 | 0.652 | 0.657 | median | 720 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 7.23 ms | 7.23 ms | 7.24 ms | median | 720 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.975 | 0.975 | 0.975 | median | 720 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.21 | 1.19 | 1.21 | median | 720 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 137 kB | 136 kB | 137 kB | median | 720 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 720 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 178 ms | 178 ms | 178 ms | median | 720 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 274 ms | 274 ms | 299 ms | median | 720 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 170 ms | 170 ms | 171 ms | median | 720 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.95 | 6.95 | 6.95 | median | 417 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.971 | 0.968 | 0.972 | median | 417 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 101 kB | 101 kB | 101 kB | median | 417 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 94.9 kB | 94.9 kB | 94.9 kB | median | 417 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 3.13 kB | 3.13 kB | 3.13 kB | median | 417 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 3.18 kB | 3.17 kB | 3.18 kB | median | 417 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.626 | 0.626 | 0.628 | median | 417 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 9.24 ms | 9.24 ms | 9.24 ms | median | 417 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.974 | 0.974 | 0.974 | median | 417 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 417 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 104 kB | 104 kB | 104 kB | median | 417 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 64 | 64 | 64 | median | 417 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 172 ms | 172 ms | 172 ms | median | 417 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 173 ms | 173 ms | 173 ms | median | 417 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 553 ms | 553 ms | 553 ms | median | 417 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.9 | 6.9 | 6.9 | median | 414 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.95 | 0.949 | 0.954 | median | 414 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 99.8 kB | 99.8 kB | 99.8 kB | median | 414 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 93.5 kB | 93.5 kB | 93.5 kB | median | 414 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 3.12 kB | 3.12 kB | 3.12 kB | median | 414 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 3.16 kB | 3.16 kB | 3.16 kB | median | 414 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.615 | 0.608 | 0.617 | median | 414 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 9.21 ms | 9.21 ms | 9.21 ms | median | 414 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.974 | 0.974 | 0.974 | median | 414 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.03 | 1.03 | 1.04 | median | 414 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 103 kB | 103 kB | 103 kB | median | 414 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 65 | 65 | 65 | median | 414 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 172 ms | 172 ms | 172 ms | median | 414 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 173 ms | 173 ms | 173 ms | median | 414 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 176 ms | 176 ms | 176 ms | median | 414 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.5 | 5.5 | 5.52 | median | 496 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.97 | 0.968 | 0.971 | median | 496 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 151 kB | 150 kB | 151 kB | median | 496 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 496 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 4.71 kB | 4.7 kB | 4.71 kB | median | 496 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 4.77 kB | 4.75 kB | 4.77 kB | median | 496 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.643 | 0.642 | 0.643 | median | 496 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 9.57 ms | 9.55 ms | 9.57 ms | median | 496 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.975 | 0.975 | 0.975 | median | 496 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.965 | 0.965 | 0.968 | median | 496 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 156 kB | 155 kB | 156 kB | median | 496 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 80 | 80 | 80 | median | 496 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 179 ms | 179 ms | 179 ms | median | 496 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 180 ms | 180 ms | 180 ms | median | 496 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.56 s | 5.56 s | 5.56 s | median | 496 |

<a id="t17-n25-f16-variant-min-pk"></a>

## t = 17, n = 25, f = 16, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t17-n25-f16-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t17-n25-f16-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-later-t17-n25-f16-variant-min-pk"></a>coordinator-bytes-later | 544 B | 544 B | 544 B | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-variant-min-pk"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-pk"></a>cpu-coordinator | 3.56 ms | 3.56 ms | 3.56 ms | median | 350 |
| <a id="cpu-coordinator-online-t17-n25-f16-variant-min-pk"></a>cpu-coordinator-online | 3.56 ms | 3.56 ms | 3.56 ms | median | 350 |
| <a id="cpu-party-t17-n25-f16-variant-min-pk"></a>cpu-party | 389 µs | 388 µs | 390 µs | median | 350 |
| <a id="cpu-party-mean-t17-n25-f16-variant-min-pk"></a>cpu-party-mean | 380 µs | 380 µs | 381 µs | median | 350 |
| <a id="cpu-party-mean-online-t17-n25-f16-variant-min-pk"></a>cpu-party-mean-online | 380 µs | 380 µs | 381 µs | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-variant-min-pk"></a>cpu-party-online | 389 µs | 388 µs | 390 µs | median | 350 |
| <a id="in-bytes-later-t17-n25-f16-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t17-n25-f16-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-variant-min-pk"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-variant-min-pk"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-variant-min-pk"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-pk"></a>verify-time | 1.14 ms | 1.14 ms | 1.14 ms | median | 248 |
| <a id="wall-t17-n25-f16-variant-min-pk"></a>wall | 3.96 ms | 3.96 ms | 3.96 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-variant-min-pk"></a>wall-first | 4 ms | 3.99 ms | 4.01 ms | median | 7 |
| <a id="wall-online-t17-n25-f16-variant-min-pk"></a>wall-online | 3.96 ms | 3.96 ms | 3.96 ms | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-variant-min-pk"></a>wall-online-p90 | 3.97 ms | 3.96 ms | 4.25 ms | p90 | 350 |

<a id="t17-n25-f16-variant-min-sig"></a>

## t = 17, n = 25, f = 16, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-later-t17-n25-f16-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t17-n25-f16-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-later-t17-n25-f16-variant-min-sig"></a>coordinator-bytes-later | 544 B | 544 B | 544 B | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-variant-min-sig"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-sig"></a>cpu-coordinator | 2.21 ms | 2.21 ms | 2.21 ms | median | 350 |
| <a id="cpu-coordinator-online-t17-n25-f16-variant-min-sig"></a>cpu-coordinator-online | 2.21 ms | 2.21 ms | 2.21 ms | median | 350 |
| <a id="cpu-party-t17-n25-f16-variant-min-sig"></a>cpu-party | 170 µs | 168 µs | 170 µs | median | 350 |
| <a id="cpu-party-mean-t17-n25-f16-variant-min-sig"></a>cpu-party-mean | 160 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-mean-online-t17-n25-f16-variant-min-sig"></a>cpu-party-mean-online | 160 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-variant-min-sig"></a>cpu-party-online | 170 µs | 168 µs | 170 µs | median | 350 |
| <a id="in-bytes-later-t17-n25-f16-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t17-n25-f16-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-variant-min-sig"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-variant-min-sig"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-variant-min-sig"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-sig"></a>verify-time | 1.01 ms | 1.01 ms | 1.01 ms | median | 248 |
| <a id="wall-t17-n25-f16-variant-min-sig"></a>wall | 2.39 ms | 2.38 ms | 2.39 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-variant-min-sig"></a>wall-first | 2.4 ms | 2.39 ms | 2.42 ms | median | 7 |
| <a id="wall-online-t17-n25-f16-variant-min-sig"></a>wall-online | 2.39 ms | 2.38 ms | 2.39 ms | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-variant-min-sig"></a>wall-online-p90 | 2.4 ms | 2.39 ms | 2.43 ms | p90 | 350 |

<a id="t17-n25-f8-group-costs"></a>

## t = 17, n = 25, f = 8, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t17-n25-f8-group-costs"></a>cost-assemble | 884 µs | 884 µs | 884 µs | median | 1 |
| <a id="cost-check-t17-n25-f8-group-costs"></a>cost-check | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-form-t17-n25-f8-group-costs"></a>cost-form | 1.74 ms | 1.74 ms | 1.74 ms | median | 1 |
| <a id="cost-form-vote-t17-n25-f8-group-costs"></a>cost-form-vote | 64 µs | 64 µs | 64 µs | median | 1 |
| <a id="cost-hash-t17-n25-f8-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t17-n25-f8-group-costs"></a>cost-later-check | 921 µs | 921 µs | 921 µs | median | 1 |
| <a id="cost-later-form-t17-n25-f8-group-costs"></a>cost-later-form | 1.74 ms | 1.74 ms | 1.74 ms | median | 1 |
| <a id="cost-later-form-vote-t17-n25-f8-group-costs"></a>cost-later-form-vote | 64 µs | 64 µs | 64 µs | median | 1 |
| <a id="cost-sign-t17-n25-f8-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t17-n25-f8-group-costs"></a>cost-single | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-vote-t17-n25-f8-group-costs"></a>cost-vote | 145 µs | 145 µs | 145 µs | median | 1 |
| <a id="cost-votes-t17-n25-f8-group-costs"></a>cost-votes | 1.01 ms | 1.01 ms | 1.01 ms | median | 1 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads1"></a>verify-time | 921 µs | 920 µs | 922 µs | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 2.83 ms | 2.83 ms | 2.83 ms | median | 62 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads4"></a>verify-time | 921 µs | 920 µs | 923 µs | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.57 ms | 1.57 ms | 1.57 ms | median | 124 |

<a id="t17-n25-f8-library-commonware-keys-cached"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-commonware-keys-cached"></a>cpu-verify-vote | 922 µs | 921 µs | 923 µs | median | 248 |

<a id="t17-n25-f8-library-commonware-seed-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 5.04 ms | 5.03 ms | 5.04 ms | median | 31 |

<a id="t17-n25-f8-library-commonware-seed-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.12 ms | 1.12 ms | 1.13 ms | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 2.2 ms | 2.2 ms | 2.22 ms | median | 62 |

<a id="t17-n25-f8-library-commonware-seed-keys-cached"></a>

## t = 17, n = 25, f = 8, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 124 |

<a id="t17-n25-f8-variant-simplex-seed-keys-cached"></a>

## t = 17, n = 25, f = 8, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t17-n25-f8-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 5.03 ms | 5.03 ms | 5.04 ms | median | 31 |
| <a id="cpu-form-notarization-t17-n25-f8-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 5.03 ms | 5.03 ms | 5.04 ms | median | 31 |
| <a id="cpu-view-t17-n25-f8-variant-simplex-seed-keys-cached"></a>cpu-view | 10.7 ms | 10.7 ms | 10.7 ms | median | 31 |
| <a id="verify-time-t17-n25-f8-variant-simplex-seed-keys-cached"></a>verify-time | 1.24 ms | 1.24 ms | 1.25 ms | median | 31 |

<a id="t17-n25-f8-library-commonware"></a>

## t = 17, n = 25, f = 8, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-commonware"></a>cpu-assemble | 876 µs | 876 µs | 877 µs | median | 248 |
| <a id="cpu-sign-vote-t17-n25-f8-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t17-n25-f8-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t17-n25-f8-library-commonware-seed"></a>

## t = 17, n = 25, f = 8, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-commonware-seed"></a>cpu-assemble | 1.74 ms | 1.73 ms | 1.74 ms | median | 124 |
| <a id="cpu-sign-vote-t17-n25-f8-library-commonware-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t17-n25-f8-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t17-n25-f8-variant-min-pk"></a>

## t = 17, n = 25, f = 8, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f8-variant-min-pk"></a>bytes-keygen | 5.95 kB | 5.95 kB | 5.95 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-variant-min-pk"></a>coordinator-bytes-keygen | 1.83 MB | 1.83 MB | 1.83 MB | mean | 7 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-variant-min-pk"></a>cpu-coordinator-keygen | 56.6 ms | 56.6 ms | 56.6 ms | median | 7 |
| <a id="cpu-party-keygen-t17-n25-f8-variant-min-pk"></a>cpu-party-keygen | 73.7 ms | 73.7 ms | 73.7 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-variant-min-pk"></a>cpu-party-mean-keygen | 72.7 ms | 72.7 ms | 72.7 ms | median | 7 |
| <a id="in-bytes-keygen-t17-n25-f8-variant-min-pk"></a>in-bytes-keygen | 73.5 kB | 73.5 kB | 73.5 kB | mean | 7 |
| <a id="rounds-keygen-t17-n25-f8-variant-min-pk"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t17-n25-f8-variant-min-pk"></a>wall-keygen | 133 ms | 133 ms | 133 ms | median | 7 |

<a id="t17-n25-f8-variant-min-sig"></a>

## t = 17, n = 25, f = 8, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f8-variant-min-sig"></a>bytes-keygen | 7.58 kB | 7.58 kB | 7.58 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-variant-min-sig"></a>coordinator-bytes-keygen | 2.51 MB | 2.51 MB | 2.51 MB | mean | 7 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-variant-min-sig"></a>cpu-coordinator-keygen | 91.7 ms | 91.6 ms | 91.8 ms | median | 7 |
| <a id="cpu-party-keygen-t17-n25-f8-variant-min-sig"></a>cpu-party-keygen | 111 ms | 111 ms | 111 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-variant-min-sig"></a>cpu-party-mean-keygen | 110 ms | 110 ms | 110 ms | median | 7 |
| <a id="in-bytes-keygen-t17-n25-f8-variant-min-sig"></a>in-bytes-keygen | 101 kB | 101 kB | 101 kB | mean | 7 |
| <a id="rounds-keygen-t17-n25-f8-variant-min-sig"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t17-n25-f8-variant-min-sig"></a>wall-keygen | 207 ms | 207 ms | 207 ms | median | 7 |

<a id="t17-n25-f8-variant-simplex-seed"></a>

## t = 17, n = 25, f = 8, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t17-n25-f8-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 1054 |
| <a id="vote-bytes-t17-n25-f8-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.2 | 9.2 | 9.2 | median | 276 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.658 | 0.658 | 0.658 | median | 276 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 13.2 kB | 13.2 kB | 13.2 kB | median | 276 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 276 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.05 kB | 6.05 kB | 6.05 kB | median | 276 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.12 kB | 6.12 kB | 6.12 kB | median | 276 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.62 | 0.62 | 0.62 | median | 276 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 10.1 ms | 10.1 ms | 10.1 ms | median | 276 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.948 | 0.948 | 0.948 | median | 276 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.06 | 1.06 | 1.06 | median | 276 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 18.9 kB | 18.9 kB | 18.9 kB | median | 276 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 163 ms | 163 ms | 163 ms | median | 276 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 163 ms | 163 ms | 163 ms | median | 276 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.4 | 7.4 | 7.4 | median | 222 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.945 | 0.945 | 0.945 | median | 222 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 110 kB | 110 kB | 110 kB | median | 222 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 97.4 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.05 kB | 6.05 kB | 6.05 kB | median | 222 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.12 kB | 6.12 kB | 6.12 kB | median | 222 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.627 | 0.627 | 0.627 | median | 222 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 10.4 ms | 10.4 ms | 10.4 ms | median | 222 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.969 | 0.969 | 0.969 | median | 222 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 222 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 115 kB | 115 kB | 115 kB | median | 222 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 189 ms | 189 ms | 189 ms | median | 222 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 190 ms | 190 ms | 190 ms | median | 222 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.56 | 1.56 | 1.56 | median | 300 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 0.949 | 0.946 | 0.955 | median | 300 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 158 kB | 158 kB | 158 kB | median | 300 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 300 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 6.99 kB | 6.99 kB | 6.99 kB | median | 300 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 7.08 kB | 7.08 kB | 7.08 kB | median | 300 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.632 | 0.613 | 0.646 | median | 300 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 13 ms | 13 ms | 13 ms | median | 300 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.969 | 0.969 | 0.969 | median | 300 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.991 | 0.907 | 1.12 | median | 300 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 165 kB | 165 kB | 165 kB | median | 300 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 300 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 189 ms | 189 ms | 189 ms | median | 300 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 190 ms | 190 ms | 190 ms | median | 300 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 12.8 s | 12.8 s | 12.8 s | median | 300 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 7.47 | 7.47 | 7.47 | median | 672 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.962 | 0.953 | 0.979 | median | 672 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 139 kB | 139 kB | 139 kB | median | 672 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 30.6 kB | 30.6 kB | 30.8 kB | median | 672 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 97.2 kB | 97.2 kB | 97.2 kB | median | 672 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 6.13 kB | 6.13 kB | 6.13 kB | median | 672 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 5.24 kB | 5.24 kB | 5.24 kB | median | 672 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.646 | 0.637 | 0.661 | median | 672 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 9.26 ms | 9.26 ms | 9.26 ms | median | 672 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.969 | 0.884 | 0.969 | median | 672 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.22 | 1.2 | 1.22 | median | 672 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 144 kB | 144 kB | 145 kB | median | 672 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 672 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 190 ms | 190 ms | 190 ms | median | 672 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 672 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 178 ms | 178 ms | 178 ms | median | 672 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.6 | 6.6 | 6.6 | median | 396 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.952 | 0.951 | 0.959 | median | 396 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 106 kB | 106 kB | 106 kB | median | 396 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.8 kB | 96.8 kB | 96.8 kB | median | 396 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.68 kB | 4.68 kB | 4.68 kB | median | 396 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 4.74 kB | 4.74 kB | 4.74 kB | median | 396 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.628 | 0.603 | 0.63 | median | 396 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 11.9 ms | 11.9 ms | 11.9 ms | median | 396 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.967 | 0.967 | 0.967 | median | 396 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.02 | 1.01 | 1.06 | median | 396 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 111 kB | 111 kB | 111 kB | median | 396 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 60 | 60 | 60 | median | 396 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 181 ms | 181 ms | 181 ms | median | 396 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 181 ms | 181 ms | 181 ms | median | 396 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 788 ms | 788 ms | 788 ms | median | 396 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.5 | 6.5 | 6.5 | median | 390 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.945 | 0.945 | 0.951 | median | 390 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 106 kB | 106 kB | 106 kB | median | 390 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 390 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.69 kB | 4.69 kB | 4.69 kB | median | 390 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 4.75 kB | 4.75 kB | 4.75 kB | median | 390 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.626 | 0.607 | 0.646 | median | 390 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 12 ms | 12 ms | 12 ms | median | 390 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.967 | 0.967 | 0.967 | median | 390 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.01 | 0.978 | 1.04 | median | 390 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 110 kB | 110 kB | 110 kB | median | 390 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 62 | 62 | 62 | median | 390 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 181 ms | 181 ms | 181 ms | median | 390 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 181 ms | 181 ms | 181 ms | median | 390 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 185 ms | 185 ms | 185 ms | median | 390 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.1 | 5.1 | 5.1 | median | 459 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.936 | 0.935 | 0.938 | median | 459 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 157 kB | 157 kB | 157 kB | median | 459 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 142 kB | 142 kB | 142 kB | median | 459 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 7.08 kB | 7.08 kB | 7.08 kB | median | 459 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 7.16 kB | 7.16 kB | 7.16 kB | median | 459 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.642 | 0.621 | 0.643 | median | 459 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 12.5 ms | 12.5 ms | 12.5 ms | median | 459 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.969 | 0.969 | 0.969 | median | 459 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.01 | 0.987 | 1.02 | median | 459 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 164 kB | 164 kB | 164 kB | median | 459 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 78 | 78 | 78 | median | 459 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 191 ms | 191 ms | 191 ms | median | 459 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 191 ms | 191 ms | 191 ms | median | 459 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.79 s | 5.79 s | 5.79 s | median | 459 |

<a id="t25-n37-f12-group-costs"></a>

## t = 25, n = 37, f = 12, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t25-n37-f12-group-costs"></a>cost-assemble | 1.15 ms | 1.15 ms | 1.15 ms | median | 1 |
| <a id="cost-check-t25-n37-f12-group-costs"></a>cost-check | 924 µs | 924 µs | 924 µs | median | 1 |
| <a id="cost-form-t25-n37-f12-group-costs"></a>cost-form | 2.02 ms | 2.02 ms | 2.02 ms | median | 1 |
| <a id="cost-form-vote-t25-n37-f12-group-costs"></a>cost-form-vote | 64.1 µs | 64.1 µs | 64.1 µs | median | 1 |
| <a id="cost-hash-t25-n37-f12-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t25-n37-f12-group-costs"></a>cost-later-check | 921 µs | 921 µs | 921 µs | median | 1 |
| <a id="cost-later-form-t25-n37-f12-group-costs"></a>cost-later-form | 2.01 ms | 2.01 ms | 2.01 ms | median | 1 |
| <a id="cost-later-form-vote-t25-n37-f12-group-costs"></a>cost-later-form-vote | 63.8 µs | 63.8 µs | 63.8 µs | median | 1 |
| <a id="cost-sign-t25-n37-f12-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t25-n37-f12-group-costs"></a>cost-single | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-vote-t25-n37-f12-group-costs"></a>cost-vote | 141 µs | 141 µs | 141 µs | median | 1 |
| <a id="cost-votes-t25-n37-f12-group-costs"></a>cost-votes | 1.02 ms | 1.02 ms | 1.02 ms | median | 1 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads1"></a>verify-time | 922 µs | 922 µs | 923 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 3.63 ms | 3.63 ms | 3.64 ms | median | 62 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads4"></a>verify-time | 923 µs | 922 µs | 924 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.78 ms | 1.77 ms | 1.78 ms | median | 62 |

<a id="t25-n37-f12-library-commonware-keys-cached"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-commonware-keys-cached"></a>cpu-verify-vote | 922 µs | 921 µs | 923 µs | median | 248 |

<a id="t25-n37-f12-library-commonware-seed-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 6.61 ms | 6.61 ms | 6.62 ms | median | 31 |

<a id="t25-n37-f12-library-commonware-seed-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.13 ms | 1.13 ms | 1.14 ms | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 2.63 ms | 2.62 ms | 2.66 ms | median | 62 |

<a id="t25-n37-f12-library-commonware-seed-keys-cached"></a>

## t = 25, n = 37, f = 12, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |

<a id="t25-n37-f12-variant-simplex-seed-keys-cached"></a>

## t = 25, n = 37, f = 12, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t25-n37-f12-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 6.61 ms | 6.6 ms | 6.61 ms | median | 31 |
| <a id="cpu-form-notarization-t25-n37-f12-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 6.61 ms | 6.59 ms | 6.61 ms | median | 31 |
| <a id="cpu-view-t25-n37-f12-variant-simplex-seed-keys-cached"></a>cpu-view | 13.8 ms | 13.8 ms | 13.8 ms | median | 31 |
| <a id="verify-time-t25-n37-f12-variant-simplex-seed-keys-cached"></a>verify-time | 1.24 ms | 1.24 ms | 1.25 ms | median | 31 |

<a id="t25-n37-f12-library-commonware"></a>

## t = 25, n = 37, f = 12, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-commonware"></a>cpu-assemble | 1.15 ms | 1.15 ms | 1.16 ms | median | 248 |
| <a id="cpu-sign-vote-t25-n37-f12-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t25-n37-f12-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t25-n37-f12-library-commonware-seed"></a>

## t = 25, n = 37, f = 12, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-commonware-seed"></a>cpu-assemble | 2.28 ms | 2.28 ms | 2.28 ms | median | 124 |
| <a id="cpu-sign-vote-t25-n37-f12-library-commonware-seed"></a>cpu-sign-vote | 310 µs | 309 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t25-n37-f12-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t25-n37-f12-variant-simplex-seed"></a>

## t = 25, n = 37, f = 12, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t25-n37-f12-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 1550 |
| <a id="vote-bytes-t25-n37-f12-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t34-n50-f16-group-costs"></a>

## t = 34, n = 50, f = 16, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t34-n50-f16-group-costs"></a>cost-assemble | 1.34 ms | 1.34 ms | 1.34 ms | median | 1 |
| <a id="cost-check-t34-n50-f16-group-costs"></a>cost-check | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-form-t34-n50-f16-group-costs"></a>cost-form | 2.2 ms | 2.2 ms | 2.2 ms | median | 1 |
| <a id="cost-form-vote-t34-n50-f16-group-costs"></a>cost-form-vote | 64 µs | 64 µs | 64 µs | median | 1 |
| <a id="cost-hash-t34-n50-f16-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t34-n50-f16-group-costs"></a>cost-later-check | 921 µs | 921 µs | 921 µs | median | 1 |
| <a id="cost-later-form-t34-n50-f16-group-costs"></a>cost-later-form | 2.21 ms | 2.21 ms | 2.21 ms | median | 1 |
| <a id="cost-later-form-vote-t34-n50-f16-group-costs"></a>cost-later-form-vote | 63.8 µs | 63.8 µs | 63.8 µs | median | 1 |
| <a id="cost-sign-t34-n50-f16-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t34-n50-f16-group-costs"></a>cost-single | 925 µs | 925 µs | 925 µs | median | 1 |
| <a id="cost-vote-t34-n50-f16-group-costs"></a>cost-vote | 131 µs | 131 µs | 131 µs | median | 1 |
| <a id="cost-votes-t34-n50-f16-group-costs"></a>cost-votes | 1.03 ms | 1.03 ms | 1.03 ms | median | 1 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.91 | 8.91 | 8.91 | median | 267 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.647 | 0.647 | 0.647 | median | 267 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 22.4 kB | 22.4 kB | 22.4 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 10.6 kB | 10.6 kB | 10.6 kB | median | 267 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 10.7 kB | 10.7 kB | 10.7 kB | median | 267 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.615 | 0.615 | 0.615 | median | 267 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 15 ms | 15 ms | 15 ms | median | 267 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.925 | 0.925 | 0.925 | median | 267 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.08 | 1.08 | 1.08 | median | 267 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 32.3 kB | 32.3 kB | 32.3 kB | median | 267 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 168 ms | 168 ms | 168 ms | median | 267 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 168 ms | 168 ms | 168 ms | median | 267 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.27 | 6.26 | 6.27 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.91 | 0.91 | 0.91 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 120 kB | 120 kB | 120 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 99.1 kB | 99.1 kB | 99.1 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 10.6 kB | 10.6 kB | 10.6 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 10.7 kB | 10.7 kB | 10.7 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.626 | 0.625 | 0.626 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 15.6 ms | 15.6 ms | 15.6 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.959 | 0.959 | 0.959 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 130 kB | 130 kB | 130 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 215 ms | 215 ms | 215 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 216 ms | 216 ms | 216 ms | median | 189 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.48 | 1.48 | 1.48 | median | 387 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 0.905 | 0.901 | 0.913 | median | 387 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 172 kB | 172 kB | 172 kB | median | 387 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 147 kB | 147 kB | median | 387 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 12.3 kB | 12.3 kB | 12.3 kB | median | 387 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 12.5 kB | 12.5 kB | 12.5 kB | median | 387 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.596 | 0.584 | 0.604 | median | 387 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 19.4 ms | 19.4 ms | 19.4 ms | median | 387 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.959 | 0.959 | 0.959 | median | 387 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 1.21 | 1.16 | 1.29 | median | 387 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 184 kB | 184 kB | 184 kB | median | 387 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 63 | 63 | 63 | median | 387 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 215 ms | 215 ms | 215 ms | median | 387 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 216 ms | 216 ms | 216 ms | median | 387 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 22.3 s | 22.3 s | 22.3 s | median | 387 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 6.43 | 6.43 | 6.43 | median | 579 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.972 | 0.96 | 0.973 | median | 579 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 149 kB | 148 kB | 149 kB | median | 579 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 30.8 kB | 30.3 kB | 31.1 kB | median | 579 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98 kB | 98 kB | 98 kB | median | 579 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 10.7 kB | 10.7 kB | 10.7 kB | median | 579 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 9.08 kB | 9.08 kB | 9.08 kB | median | 579 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.664 | 0.659 | 0.67 | median | 579 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 13.5 ms | 13.4 ms | 13.5 ms | median | 579 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.832 | 0.832 | 0.832 | median | 579 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.2 | 1.2 | 1.21 | median | 579 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 158 kB | 157 kB | 158 kB | median | 579 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 579 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 217 ms | 217 ms | 217 ms | median | 579 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 352 ms | 326 ms | 353 ms | median | 579 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 195 ms | 195 ms | 195 ms | median | 579 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.15 | 6.15 | 6.15 | median | 369 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.907 | 0.906 | 0.912 | median | 369 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 114 kB | 114 kB | 114 kB | median | 369 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 97.8 kB | 97.8 kB | median | 369 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 7.91 kB | 7.91 kB | 7.91 kB | median | 369 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.04 kB | 8.03 kB | 8.04 kB | median | 369 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.541 | 0.536 | 0.543 | median | 369 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 16.7 ms | 16.7 ms | 16.7 ms | median | 369 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.955 | 0.955 | 0.955 | median | 369 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.17 | 1.17 | 1.18 | median | 369 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 122 kB | 122 kB | 122 kB | median | 369 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 42 | 42 | 42 | median | 369 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 199 ms | 199 ms | 199 ms | median | 369 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 200 ms | 200 ms | 200 ms | median | 369 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 1.34 s | 1.34 s | 1.34 s | median | 369 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 5.75 | 5.75 | 5.75 | median | 345 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 0.917 | 0.917 | 0.919 | median | 345 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 114 kB | 114 kB | 114 kB | median | 345 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 97.8 kB | 97.8 kB | median | 345 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 8.22 kB | 8.22 kB | 8.22 kB | median | 345 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.36 kB | 8.36 kB | 8.36 kB | median | 345 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.594 | 0.587 | 0.604 | median | 345 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 17.7 ms | 17.7 ms | 17.7 ms | median | 345 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.956 | 0.956 | 0.956 | median | 345 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.05 | 1.04 | 1.06 | median | 345 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 123 kB | 123 kB | 123 kB | median | 345 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 56 | 56 | 56 | median | 345 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 200 ms | 200 ms | 200 ms | median | 345 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 200 ms | 200 ms | 200 ms | median | 345 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 205 ms | 205 ms | 205 ms | median | 345 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 4.37 | 4.37 | 4.37 | median | 393 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 0.902 | 0.9 | 0.903 | median | 393 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 170 kB | 170 kB | 170 kB | median | 393 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 393 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 12.5 kB | 12.5 kB | 12.5 kB | median | 393 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 12.6 kB | 12.6 kB | 12.6 kB | median | 393 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.606 | 0.602 | 0.608 | median | 393 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 18.8 ms | 18.8 ms | 18.8 ms | median | 393 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.959 | 0.959 | 0.959 | median | 393 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.02 | 1.01 | 1.03 | median | 393 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 182 kB | 182 kB | 182 kB | median | 393 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 72 | 72 | 72 | median | 393 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 217 ms | 217 ms | 217 ms | median | 393 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 218 ms | 218 ms | 218 ms | median | 393 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.84 s | 5.84 s | 5.84 s | median | 393 |

<a id="t43-n64-f21-group-costs"></a>

## t = 43, n = 64, f = 21, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t43-n64-f21-group-costs"></a>cost-assemble | 1.6 ms | 1.6 ms | 1.6 ms | median | 1 |
| <a id="cost-check-t43-n64-f21-group-costs"></a>cost-check | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-form-t43-n64-f21-group-costs"></a>cost-form | 2.46 ms | 2.46 ms | 2.46 ms | median | 1 |
| <a id="cost-form-vote-t43-n64-f21-group-costs"></a>cost-form-vote | 64.4 µs | 64.4 µs | 64.4 µs | median | 1 |
| <a id="cost-hash-t43-n64-f21-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t43-n64-f21-group-costs"></a>cost-later-check | 926 µs | 926 µs | 926 µs | median | 1 |
| <a id="cost-later-form-t43-n64-f21-group-costs"></a>cost-later-form | 2.46 ms | 2.46 ms | 2.46 ms | median | 1 |
| <a id="cost-later-form-vote-t43-n64-f21-group-costs"></a>cost-later-form-vote | 63.8 µs | 63.8 µs | 63.8 µs | median | 1 |
| <a id="cost-sign-t43-n64-f21-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t43-n64-f21-group-costs"></a>cost-single | 924 µs | 924 µs | 924 µs | median | 1 |
| <a id="cost-vote-t43-n64-f21-group-costs"></a>cost-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-votes-t43-n64-f21-group-costs"></a>cost-votes | 1.03 ms | 1.03 ms | 1.03 ms | median | 1 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads1"></a>verify-time | 922 µs | 922 µs | 923 µs | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 5.25 ms | 5.25 ms | 5.26 ms | median | 31 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads4"></a>verify-time | 923 µs | 922 µs | 924 µs | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 2.21 ms | 2.21 ms | 2.22 ms | median | 62 |

<a id="t43-n64-f21-library-commonware-keys-cached"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-commonware-keys-cached"></a>cpu-verify-vote | 922 µs | 921 µs | 923 µs | median | 248 |

<a id="t43-n64-f21-library-commonware-seed-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 9.75 ms | 9.74 ms | 9.76 ms | median | 31 |

<a id="t43-n64-f21-library-commonware-seed-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.13 ms | 1.13 ms | 1.13 ms | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 3.45 ms | 3.44 ms | 3.47 ms | median | 62 |

<a id="t43-n64-f21-library-commonware-seed-keys-cached"></a>

## t = 43, n = 64, f = 21, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |

<a id="t43-n64-f21-variant-simplex-seed-keys-cached"></a>

## t = 43, n = 64, f = 21, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t43-n64-f21-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 9.75 ms | 9.74 ms | 9.76 ms | median | 31 |
| <a id="cpu-form-notarization-t43-n64-f21-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 9.76 ms | 9.75 ms | 9.77 ms | median | 31 |
| <a id="cpu-view-t43-n64-f21-variant-simplex-seed-keys-cached"></a>cpu-view | 20.1 ms | 20.1 ms | 20.1 ms | median | 31 |
| <a id="verify-time-t43-n64-f21-variant-simplex-seed-keys-cached"></a>verify-time | 1.24 ms | 1.24 ms | 1.26 ms | median | 31 |

<a id="t43-n64-f21-library-commonware"></a>

## t = 43, n = 64, f = 21, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-commonware"></a>cpu-assemble | 1.59 ms | 1.59 ms | 1.6 ms | median | 124 |
| <a id="cpu-sign-vote-t43-n64-f21-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t43-n64-f21-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t43-n64-f21-library-commonware-seed"></a>

## t = 43, n = 64, f = 21, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-commonware-seed"></a>cpu-assemble | 3.11 ms | 3.11 ms | 3.12 ms | median | 62 |
| <a id="cpu-sign-vote-t43-n64-f21-library-commonware-seed"></a>cpu-sign-vote | 310 µs | 310 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t43-n64-f21-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t43-n64-f21-variant-simplex-seed"></a>

## t = 43, n = 64, f = 21, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t43-n64-f21-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 310 µs | median | 2666 |
| <a id="vote-bytes-t43-n64-f21-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.55 | 8.55 | 8.55 | median | 255 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.648 | 0.648 | 0.648 | median | 255 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 34.5 kB | 34.5 kB | 34.5 kB | median | 255 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 255 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 255 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 255 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.615 | 0.615 | 0.615 | median | 255 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 21.7 ms | 21.7 ms | 21.7 ms | median | 255 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.898 | 0.898 | 0.898 | median | 255 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.11 | 1.11 | 1.11 | median | 255 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 50.1 kB | 50.1 kB | 50.1 kB | median | 255 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 175 ms | 175 ms | 175 ms | median | 255 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 255 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 5.2 | 5.2 | 5.2 | median | 156 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.878 | 0.878 | 0.878 | median | 156 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 133 kB | 133 kB | 133 kB | median | 156 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 99.1 kB | 99.1 kB | 99.1 kB | median | 156 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 156 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 156 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.621 | 0.621 | 0.621 | median | 156 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 22.3 ms | 22.3 ms | 22.3 ms | median | 156 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.949 | 0.949 | 0.949 | median | 156 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 156 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 148 kB | 148 kB | 148 kB | median | 156 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 250 ms | 250 ms | 250 ms | median | 156 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 251 ms | 251 ms | 251 ms | median | 156 |

<a id="t67-n100-f33-group-costs"></a>

## t = 67, n = 100, f = 33, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t67-n100-f33-group-costs"></a>cost-assemble | 2.24 ms | 2.24 ms | 2.24 ms | median | 1 |
| <a id="cost-check-t67-n100-f33-group-costs"></a>cost-check | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-form-t67-n100-f33-group-costs"></a>cost-form | 3.1 ms | 3.1 ms | 3.1 ms | median | 1 |
| <a id="cost-form-vote-t67-n100-f33-group-costs"></a>cost-form-vote | 64 µs | 64 µs | 64 µs | median | 1 |
| <a id="cost-hash-t67-n100-f33-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t67-n100-f33-group-costs"></a>cost-later-check | 920 µs | 920 µs | 920 µs | median | 1 |
| <a id="cost-later-form-t67-n100-f33-group-costs"></a>cost-later-form | 3.11 ms | 3.11 ms | 3.11 ms | median | 1 |
| <a id="cost-later-form-vote-t67-n100-f33-group-costs"></a>cost-later-form-vote | 64.1 µs | 64.1 µs | 64.1 µs | median | 1 |
| <a id="cost-sign-t67-n100-f33-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t67-n100-f33-group-costs"></a>cost-single | 924 µs | 924 µs | 924 µs | median | 1 |
| <a id="cost-vote-t67-n100-f33-group-costs"></a>cost-vote | 120 µs | 120 µs | 120 µs | median | 1 |
| <a id="cost-votes-t67-n100-f33-group-costs"></a>cost-votes | 1.05 ms | 1.05 ms | 1.05 ms | median | 1 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads1"></a>verify-time | 924 µs | 922 µs | 925 µs | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 7.51 ms | 7.5 ms | 7.52 ms | median | 31 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads4"></a>verify-time | 924 µs | 923 µs | 925 µs | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 2.86 ms | 2.85 ms | 2.86 ms | median | 62 |

<a id="t67-n100-f33-library-commonware-keys-cached"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-commonware-keys-cached"></a>cpu-verify-vote | 923 µs | 922 µs | 924 µs | median | 248 |

<a id="t67-n100-f33-library-commonware-seed-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = commonware-seed, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-seed-keys-cached-threads1"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-seed-keys-cached-threads1"></a>wall-form-notarization | 14 ms | 14 ms | 14.1 ms | median | 31 |

<a id="t67-n100-f33-library-commonware-seed-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = commonware-seed, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-seed-keys-cached-threads4"></a>verify-time | 1.13 ms | 1.12 ms | 1.13 ms | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-seed-keys-cached-threads4"></a>wall-form-notarization | 4.62 ms | 4.61 ms | 4.69 ms | median | 62 |

<a id="t67-n100-f33-library-commonware-seed-keys-cached"></a>

## t = 67, n = 100, f = 33, library = commonware-seed, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-commonware-seed-keys-cached"></a>cpu-verify-vote | 1.25 ms | 1.25 ms | 1.25 ms | median | 248 |

<a id="t67-n100-f33-variant-simplex-seed-keys-cached"></a>

## t = 67, n = 100, f = 33, variant = simplex-seed, keys = cached

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t67-n100-f33-variant-simplex-seed-keys-cached"></a>cpu-form-finalization | 14 ms | 14 ms | 14 ms | median | 31 |
| <a id="cpu-form-notarization-t67-n100-f33-variant-simplex-seed-keys-cached"></a>cpu-form-notarization | 14 ms | 14 ms | 14 ms | median | 31 |
| <a id="cpu-view-t67-n100-f33-variant-simplex-seed-keys-cached"></a>cpu-view | 28.7 ms | 28.7 ms | 28.7 ms | median | 31 |
| <a id="verify-time-t67-n100-f33-variant-simplex-seed-keys-cached"></a>verify-time | 1.25 ms | 1.24 ms | 1.25 ms | median | 31 |

<a id="t67-n100-f33-library-commonware"></a>

## t = 67, n = 100, f = 33, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-commonware"></a>cert-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-commonware"></a>cpu-assemble | 2.25 ms | 2.25 ms | 2.26 ms | median | 124 |
| <a id="cpu-sign-vote-t67-n100-f33-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t67-n100-f33-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t67-n100-f33-library-commonware-seed"></a>

## t = 67, n = 100, f = 33, library = commonware-seed

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-commonware-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-commonware-seed"></a>cpu-assemble | 4.32 ms | 4.32 ms | 4.33 ms | median | 62 |
| <a id="cpu-sign-vote-t67-n100-f33-library-commonware-seed"></a>cpu-sign-vote | 310 µs | 309 µs | 310 µs | median | 992 |
| <a id="vote-bytes-t67-n100-f33-library-commonware-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t67-n100-f33-variant-min-pk"></a>

## t = 67, n = 100, f = 33, variant = min-pk

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t67-n100-f33-variant-min-pk"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-variant-min-pk"></a>coordinator-bytes-keygen | 110 MB | 110 MB | 110 MB | mean | 7 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-variant-min-pk"></a>cpu-coordinator-keygen | 627 ms | 626 ms | 627 ms | median | 7 |
| <a id="cpu-party-keygen-t67-n100-f33-variant-min-pk"></a>cpu-party-keygen | 896 ms | 895 ms | 900 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-variant-min-pk"></a>cpu-party-mean-keygen | 879 ms | 877 ms | 879 ms | median | 7 |
| <a id="in-bytes-keygen-t67-n100-f33-variant-min-pk"></a>in-bytes-keygen | 1.1 MB | 1.1 MB | 1.1 MB | mean | 7 |
| <a id="rounds-keygen-t67-n100-f33-variant-min-pk"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t67-n100-f33-variant-min-pk"></a>wall-keygen | 1.55 s | 1.55 s | 1.55 s | median | 7 |

<a id="t67-n100-f33-variant-min-sig"></a>

## t = 67, n = 100, f = 33, variant = min-sig

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t67-n100-f33-variant-min-sig"></a>bytes-keygen | 30.1 kB | 30.1 kB | 30.1 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-variant-min-sig"></a>coordinator-bytes-keygen | 153 MB | 153 MB | 153 MB | mean | 7 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-variant-min-sig"></a>cpu-coordinator-keygen | 1.01 s | 1.01 s | 1.01 s | median | 7 |
| <a id="cpu-party-keygen-t67-n100-f33-variant-min-sig"></a>cpu-party-keygen | 1.35 s | 1.34 s | 1.35 s | median | 7 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-variant-min-sig"></a>cpu-party-mean-keygen | 1.29 s | 1.29 s | 1.29 s | median | 7 |
| <a id="in-bytes-keygen-t67-n100-f33-variant-min-sig"></a>in-bytes-keygen | 1.53 MB | 1.53 MB | 1.53 MB | mean | 7 |
| <a id="rounds-keygen-t67-n100-f33-variant-min-sig"></a>rounds-keygen | 3 | 3 | 3 | mean | 7 |
| <a id="wall-keygen-t67-n100-f33-variant-min-sig"></a>wall-keygen | 2.39 s | 2.38 s | 2.4 s | median | 7 |

<a id="t67-n100-f33-variant-simplex-seed"></a>

## t = 67, n = 100, f = 33, variant = simplex-seed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-variant-simplex-seed"></a>cert-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="cpu-sign-vote-t67-n100-f33-variant-simplex-seed"></a>cpu-sign-vote | 309 µs | 309 µs | 309 µs | median | 4154 |
| <a id="vote-bytes-t67-n100-f33-variant-simplex-seed"></a>vote-bytes | 96 B | 96 B | 96 B | mean | 1 |

<a id="t67-n100-f66-variant-min-pk"></a>

## t = 67, n = 100, f = 66, variant = min-pk

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-later-t67-n100-f66-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t67-n100-f66-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-later-t67-n100-f66-variant-min-pk"></a>coordinator-bytes-later | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-variant-min-pk"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-pk"></a>cpu-coordinator | 9.32 ms | 9.31 ms | 9.32 ms | median | 350 |
| <a id="cpu-coordinator-online-t67-n100-f66-variant-min-pk"></a>cpu-coordinator-online | 9.32 ms | 9.31 ms | 9.32 ms | median | 350 |
| <a id="cpu-party-t67-n100-f66-variant-min-pk"></a>cpu-party | 394 µs | 392 µs | 394 µs | median | 350 |
| <a id="cpu-party-mean-t67-n100-f66-variant-min-pk"></a>cpu-party-mean | 379 µs | 379 µs | 379 µs | median | 350 |
| <a id="cpu-party-mean-online-t67-n100-f66-variant-min-pk"></a>cpu-party-mean-online | 379 µs | 379 µs | 379 µs | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-variant-min-pk"></a>cpu-party-online | 394 µs | 392 µs | 394 µs | median | 350 |
| <a id="in-bytes-later-t67-n100-f66-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t67-n100-f66-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-variant-min-pk"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-variant-min-pk"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-variant-min-pk"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-pk"></a>verify-time | 1.14 ms | 1.14 ms | 1.14 ms | median | 248 |
| <a id="wall-t67-n100-f66-variant-min-pk"></a>wall | 9.72 ms | 9.71 ms | 9.73 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-variant-min-pk"></a>wall-first | 9.78 ms | 9.77 ms | 9.83 ms | median | 7 |
| <a id="wall-online-t67-n100-f66-variant-min-pk"></a>wall-online | 9.72 ms | 9.71 ms | 9.73 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-variant-min-pk"></a>wall-online-p90 | 9.75 ms | 9.72 ms | 13.5 ms | p90 | 350 |

<a id="t67-n100-f66-variant-min-sig"></a>

## t = 67, n = 100, f = 66, variant = min-sig

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-later-t67-n100-f66-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t67-n100-f66-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-later-t67-n100-f66-variant-min-sig"></a>coordinator-bytes-later | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-variant-min-sig"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-sig"></a>cpu-coordinator | 4.65 ms | 4.64 ms | 4.68 ms | median | 350 |
| <a id="cpu-coordinator-online-t67-n100-f66-variant-min-sig"></a>cpu-coordinator-online | 4.65 ms | 4.64 ms | 4.68 ms | median | 350 |
| <a id="cpu-party-t67-n100-f66-variant-min-sig"></a>cpu-party | 171 µs | 171 µs | 173 µs | median | 350 |
| <a id="cpu-party-mean-t67-n100-f66-variant-min-sig"></a>cpu-party-mean | 161 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-mean-online-t67-n100-f66-variant-min-sig"></a>cpu-party-mean-online | 161 µs | 160 µs | 161 µs | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-variant-min-sig"></a>cpu-party-online | 171 µs | 171 µs | 173 µs | median | 350 |
| <a id="in-bytes-later-t67-n100-f66-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-online-t67-n100-f66-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-variant-min-sig"></a>store | 34 B | 34 B | 34 B | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-variant-min-sig"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-variant-min-sig"></a>verify-bytes-first | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-sig"></a>verify-time | 1.01 ms | 1.01 ms | 1.01 ms | median | 248 |
| <a id="wall-t67-n100-f66-variant-min-sig"></a>wall | 4.83 ms | 4.82 ms | 4.86 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-variant-min-sig"></a>wall-first | 4.9 ms | 4.88 ms | 4.94 ms | median | 7 |
| <a id="wall-online-t67-n100-f66-variant-min-sig"></a>wall-online | 4.83 ms | 4.82 ms | 4.86 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-variant-min-sig"></a>wall-online-p90 | 4.87 ms | 4.83 ms | 5.36 ms | p90 | 350 |
