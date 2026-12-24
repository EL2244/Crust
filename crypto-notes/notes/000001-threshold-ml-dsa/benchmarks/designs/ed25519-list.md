# Measured costs: list of Ed25519 votes

Not post-quantum. See the [page](../../ideas/chain/vote-lists.md), [chain-sim](../../commonware/sim), [chain-scheme](../../commonware/scheme).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 17-of-25 7-of-10 3-of-4` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh chain-scheme` | measured, 4 | `1c7a04e568df` |  |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=1000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=100000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=ed25519-list` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.93 | 9.93 | 9.93 | median | 298 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 1.19 | 1.18 | 1.19 | median | 298 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 2.88 kB | 2.87 kB | 2.88 kB | median | 298 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 838 B | 834 B | 838 B | median | 298 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.43 kB | 1.43 kB | 1.43 kB | median | 298 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 608 B | 607 B | 608 B | median | 298 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.148 | 0.148 | 0.148 | median | 298 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 704 µs | 703 µs | 704 µs | median | 298 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.968 | 0.968 | 0.969 | median | 298 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 298 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 3.38 kB | 3.38 kB | 3.38 kB | median | 298 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 151 ms | 151 ms | 151 ms | median | 298 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 152 ms | 152 ms | 152 ms | median | 298 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.72 | 9.72 | 9.72 | median | 292 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 1 | 1 | 1 | median | 292 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 76.9 kB | 76.9 kB | 77 kB | median | 292 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 74.9 kB | 74.9 kB | 74.9 kB | median | 292 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.43 kB | 1.43 kB | 1.43 kB | median | 292 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 605 B | 605 B | 606 B | median | 292 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.178 | 0.178 | 0.178 | median | 292 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 872 µs | 872 µs | 874 µs | median | 292 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.974 | 0.973 | 0.974 | median | 292 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 292 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 77.5 kB | 77.4 kB | 77.5 kB | median | 292 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 153 ms | 153 ms | 153 ms | median | 292 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 155 ms | 155 ms | 155 ms | median | 292 |

<a id="t3-n4-f1-group-costs"></a>

## t = 3, n = 4, f = 1, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t3-n4-f1-group-costs"></a>cost-assemble | 0.753 µs | 0.753 µs | 0.753 µs | median | 1 |
| <a id="cost-check-t3-n4-f1-group-costs"></a>cost-check | 91.5 µs | 91.5 µs | 91.5 µs | median | 1 |
| <a id="cost-form-t3-n4-f1-group-costs"></a>cost-form | 35.5 µs | 35.5 µs | 35.5 µs | median | 1 |
| <a id="cost-form-vote-t3-n4-f1-group-costs"></a>cost-form-vote | 18.9 µs | 18.9 µs | 18.9 µs | median | 1 |
| <a id="cost-hash-t3-n4-f1-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t3-n4-f1-group-costs"></a>cost-later-check | 91.5 µs | 91.5 µs | 91.5 µs | median | 1 |
| <a id="cost-later-form-t3-n4-f1-group-costs"></a>cost-later-form | 35.2 µs | 35.2 µs | 35.2 µs | median | 1 |
| <a id="cost-later-form-vote-t3-n4-f1-group-costs"></a>cost-later-form-vote | 19 µs | 19 µs | 19 µs | median | 1 |
| <a id="cost-sign-t3-n4-f1-group-costs"></a>cost-sign | 18.3 µs | 18.3 µs | 18.3 µs | median | 1 |
| <a id="cost-single-t3-n4-f1-group-costs"></a>cost-single | 45 µs | 45 µs | 45 µs | median | 1 |
| <a id="cost-vote-t3-n4-f1-group-costs"></a>cost-vote | 18.5 µs | 18.5 µs | 18.5 µs | median | 1 |
| <a id="cost-votes-t3-n4-f1-group-costs"></a>cost-votes | 35.2 µs | 35.2 µs | 35.2 µs | median | 1 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads1"></a>verify-time | 87 µs | 86.8 µs | 87.4 µs | median | 1984 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 93.7 µs | 93.4 µs | 93.8 µs | median | 1984 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads4"></a>verify-time | 69.9 µs | 69.4 µs | 70.2 µs | median | 3968 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 70.3 µs | 70.1 µs | 70.6 µs | median | 3968 |

<a id="t3-n4-f1-library-commonware-keys-cached"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-commonware-keys-cached"></a>cpu-verify-vote | 43 µs | 42.9 µs | 43.3 µs | median | 3968 |

<a id="t3-n4-f1-library-commonware"></a>

## t = 3, n = 4, f = 1, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-commonware"></a>cert-bytes | 202 B | 202 B | 202 B | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-commonware"></a>cpu-assemble | 0.205 µs | 0.205 µs | 0.206 µs | median | 1015808 |
| <a id="cpu-sign-vote-t3-n4-f1-library-commonware"></a>cpu-sign-vote | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t3-n4-f1-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.86 | 9.86 | 9.87 | median | 296 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 2.03 | 2.03 | 2.04 | median | 296 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 11.7 kB | 11.7 kB | 11.7 kB | median | 296 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1 kB | 998 B | 1 kB | median | 296 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 8.9 kB | 8.9 kB | 8.92 kB | median | 296 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.82 kB | 1.82 kB | 1.82 kB | median | 296 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.185 | 0.185 | 0.185 | median | 296 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 1.27 ms | 1.27 ms | 1.27 ms | median | 296 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.952 | 0.952 | 0.952 | median | 296 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.05 | 1.05 | 1.05 | median | 296 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 13.2 kB | 13.2 kB | 13.2 kB | median | 296 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 152 ms | 152 ms | 152 ms | median | 296 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 153 ms | 153 ms | 153 ms | median | 296 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.22 | 9.22 | 9.22 | median | 276 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 1.06 | 1.06 | 1.06 | median | 276 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 101 kB | 101 kB | 101 kB | median | 276 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 89.9 kB | 89.9 kB | 89.9 kB | median | 276 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 8.89 kB | 8.89 kB | 8.89 kB | median | 276 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.81 kB | 1.81 kB | 1.81 kB | median | 276 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.209 | 0.209 | 0.21 | median | 276 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 1.49 ms | 1.49 ms | 1.49 ms | median | 276 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.967 | 0.967 | 0.967 | median | 276 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 276 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 102 kB | 102 kB | 102 kB | median | 276 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 159 ms | 159 ms | 159 ms | median | 276 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 160 ms | 160 ms | 160 ms | median | 276 |

<a id="t7-n10-f3-group-costs"></a>

## t = 7, n = 10, f = 3, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t7-n10-f3-group-costs"></a>cost-assemble | 1.05 µs | 1.05 µs | 1.05 µs | median | 1 |
| <a id="cost-check-t7-n10-f3-group-costs"></a>cost-check | 166 µs | 166 µs | 166 µs | median | 1 |
| <a id="cost-form-t7-n10-f3-group-costs"></a>cost-form | 36.1 µs | 36.1 µs | 36.1 µs | median | 1 |
| <a id="cost-form-vote-t7-n10-f3-group-costs"></a>cost-form-vote | 18.8 µs | 18.8 µs | 18.8 µs | median | 1 |
| <a id="cost-hash-t7-n10-f3-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t7-n10-f3-group-costs"></a>cost-later-check | 167 µs | 167 µs | 167 µs | median | 1 |
| <a id="cost-later-form-t7-n10-f3-group-costs"></a>cost-later-form | 36.4 µs | 36.4 µs | 36.4 µs | median | 1 |
| <a id="cost-later-form-vote-t7-n10-f3-group-costs"></a>cost-later-form-vote | 18.7 µs | 18.7 µs | 18.7 µs | median | 1 |
| <a id="cost-sign-t7-n10-f3-group-costs"></a>cost-sign | 18.3 µs | 18.3 µs | 18.3 µs | median | 1 |
| <a id="cost-single-t7-n10-f3-group-costs"></a>cost-single | 44.9 µs | 44.9 µs | 44.9 µs | median | 1 |
| <a id="cost-vote-t7-n10-f3-group-costs"></a>cost-vote | 18.8 µs | 18.8 µs | 18.8 µs | median | 1 |
| <a id="cost-votes-t7-n10-f3-group-costs"></a>cost-votes | 34.7 µs | 34.7 µs | 34.7 µs | median | 1 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads1"></a>verify-time | 156 µs | 156 µs | 156 µs | median | 1984 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 170 µs | 170 µs | 171 µs | median | 992 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads4"></a>verify-time | 93.1 µs | 91.8 µs | 93.8 µs | median | 1984 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 95.1 µs | 94.4 µs | 95.7 µs | median | 1984 |

<a id="t7-n10-f3-library-commonware-keys-cached"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-commonware-keys-cached"></a>cpu-verify-vote | 43.6 µs | 43.5 µs | 43.8 µs | median | 3968 |

<a id="t7-n10-f3-library-commonware"></a>

## t = 7, n = 10, f = 3, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-commonware"></a>cert-bytes | 459 B | 459 B | 459 B | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-commonware"></a>cpu-assemble | 0.38 µs | 0.38 µs | 0.381 µs | median | 507904 |
| <a id="cpu-sign-vote-t7-n10-f3-library-commonware"></a>cpu-sign-vote | 18.2 µs | 18.1 µs | 18.2 µs | median | 15872 |
| <a id="vote-bytes-t7-n10-f3-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.79 | 9.79 | 9.8 | median | 294 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 4.38 | 4.38 | 4.38 | median | 294 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 60.5 kB | 60.5 kB | 60.5 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 294 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 54.6 kB | 54.6 kB | 54.6 kB | median | 294 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.85 kB | 4.85 kB | 4.85 kB | median | 294 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.22 | 0.22 | 0.22 | median | 294 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 2.72 ms | 2.72 ms | 2.72 ms | median | 294 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.917 | 0.917 | 0.917 | median | 294 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.09 | 1.09 | 1.09 | median | 294 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 64.4 kB | 64.4 kB | 64.4 kB | median | 294 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 153 ms | 153 ms | 153 ms | median | 294 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 154 ms | 153 ms | 154 ms | median | 294 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.23 | 8.23 | 8.23 | median | 247 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 1.43 | 1.42 | 1.43 | median | 247 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 155 kB | 155 kB | 156 kB | median | 247 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 95.8 kB | 95.7 kB | 96.3 kB | median | 247 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 54.7 kB | 54.5 kB | 54.7 kB | median | 247 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.83 kB | 4.83 kB | 4.85 kB | median | 247 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.24 | 0.24 | 0.241 | median | 247 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.04 ms | 3.04 ms | 3.04 ms | median | 247 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.948 | 0.948 | 0.948 | median | 247 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 247 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 159 kB | 159 kB | 159 kB | median | 247 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 173 ms | 173 ms | 173 ms | median | 247 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 173 ms | 173 ms | 173 ms | median | 247 |

<a id="t17-n25-f8-group-costs"></a>

## t = 17, n = 25, f = 8, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t17-n25-f8-group-costs"></a>cost-assemble | 1.88 µs | 1.88 µs | 1.88 µs | median | 1 |
| <a id="cost-check-t17-n25-f8-group-costs"></a>cost-check | 356 µs | 356 µs | 356 µs | median | 1 |
| <a id="cost-form-t17-n25-f8-group-costs"></a>cost-form | 37.9 µs | 37.9 µs | 37.9 µs | median | 1 |
| <a id="cost-form-vote-t17-n25-f8-group-costs"></a>cost-form-vote | 19 µs | 19 µs | 19 µs | median | 1 |
| <a id="cost-hash-t17-n25-f8-group-costs"></a>cost-hash | 758 µs | 758 µs | 758 µs | median | 1 |
| <a id="cost-later-check-t17-n25-f8-group-costs"></a>cost-later-check | 357 µs | 357 µs | 357 µs | median | 1 |
| <a id="cost-later-form-t17-n25-f8-group-costs"></a>cost-later-form | 38.2 µs | 38.2 µs | 38.2 µs | median | 1 |
| <a id="cost-later-form-vote-t17-n25-f8-group-costs"></a>cost-later-form-vote | 19 µs | 19 µs | 19 µs | median | 1 |
| <a id="cost-sign-t17-n25-f8-group-costs"></a>cost-sign | 18.7 µs | 18.7 µs | 18.7 µs | median | 1 |
| <a id="cost-single-t17-n25-f8-group-costs"></a>cost-single | 45.4 µs | 45.4 µs | 45.4 µs | median | 1 |
| <a id="cost-vote-t17-n25-f8-group-costs"></a>cost-vote | 18.9 µs | 18.9 µs | 18.9 µs | median | 1 |
| <a id="cost-votes-t17-n25-f8-group-costs"></a>cost-votes | 35.7 µs | 35.7 µs | 35.7 µs | median | 1 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads1"></a>verify-time | 334 µs | 333 µs | 335 µs | median | 496 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 369 µs | 368 µs | 371 µs | median | 496 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads4"></a>verify-time | 141 µs | 141 µs | 145 µs | median | 1984 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 144 µs | 143 µs | 147 µs | median | 1984 |

<a id="t17-n25-f8-library-commonware-keys-cached"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-commonware-keys-cached"></a>cpu-verify-vote | 43.1 µs | 43 µs | 43.3 µs | median | 3968 |

<a id="t17-n25-f8-library-commonware"></a>

## t = 17, n = 25, f = 8, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-commonware"></a>cert-bytes | 1.1 kB | 1.1 kB | 1.1 kB | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-commonware"></a>cpu-assemble | 0.843 µs | 0.84 µs | 0.845 µs | median | 126976 |
| <a id="cpu-sign-vote-t17-n25-f8-library-commonware"></a>cpu-sign-vote | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t17-n25-f8-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.71 | 9.71 | 9.72 | median | 291 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 6.31 | 6.31 | 6.31 | median | 291 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 127 kB | 127 kB | 127 kB | median | 291 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 291 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 119 kB | 119 kB | 119 kB | median | 291 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 7.26 kB | 7.26 kB | 7.26 kB | median | 291 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.239 | 0.239 | 0.239 | median | 291 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.89 ms | 3.89 ms | 3.89 ms | median | 291 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.898 | 0.898 | 0.898 | median | 291 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.11 | 1.11 | 1.11 | median | 291 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 133 kB | 133 kB | 133 kB | median | 291 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 154 ms | 154 ms | 154 ms | median | 291 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 155 ms | 155 ms | 155 ms | median | 291 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.58 | 7.58 | 7.58 | median | 228 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 1.93 | 1.93 | 1.93 | median | 228 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 224 kB | 224 kB | 224 kB | median | 228 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 97.6 kB | 97.6 kB | 97.6 kB | median | 228 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 119 kB | 119 kB | 119 kB | median | 228 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 7.24 kB | 7.24 kB | 7.24 kB | median | 228 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.257 | 0.257 | 0.257 | median | 228 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 4.28 ms | 4.28 ms | 4.28 ms | median | 228 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.938 | 0.938 | 0.938 | median | 228 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.05 | 1.05 | 1.05 | median | 228 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 230 kB | 230 kB | 230 kB | median | 228 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 183 ms | 183 ms | 183 ms | median | 228 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 184 ms | 184 ms | 184 ms | median | 228 |

<a id="t25-n37-f12-group-costs"></a>

## t = 25, n = 37, f = 12, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t25-n37-f12-group-costs"></a>cost-assemble | 2.75 µs | 2.75 µs | 2.75 µs | median | 1 |
| <a id="cost-check-t25-n37-f12-group-costs"></a>cost-check | 507 µs | 507 µs | 507 µs | median | 1 |
| <a id="cost-form-t25-n37-f12-group-costs"></a>cost-form | 39.3 µs | 39.3 µs | 39.3 µs | median | 1 |
| <a id="cost-form-vote-t25-n37-f12-group-costs"></a>cost-form-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-hash-t25-n37-f12-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t25-n37-f12-group-costs"></a>cost-later-check | 509 µs | 509 µs | 509 µs | median | 1 |
| <a id="cost-later-form-t25-n37-f12-group-costs"></a>cost-later-form | 39.7 µs | 39.7 µs | 39.7 µs | median | 1 |
| <a id="cost-later-form-vote-t25-n37-f12-group-costs"></a>cost-later-form-vote | 18.9 µs | 18.9 µs | 18.9 µs | median | 1 |
| <a id="cost-sign-t25-n37-f12-group-costs"></a>cost-sign | 18.2 µs | 18.2 µs | 18.2 µs | median | 1 |
| <a id="cost-single-t25-n37-f12-group-costs"></a>cost-single | 46.3 µs | 46.3 µs | 46.3 µs | median | 1 |
| <a id="cost-vote-t25-n37-f12-group-costs"></a>cost-vote | 18.9 µs | 18.9 µs | 18.9 µs | median | 1 |
| <a id="cost-votes-t25-n37-f12-group-costs"></a>cost-votes | 37 µs | 37 µs | 37 µs | median | 1 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads1"></a>verify-time | 487 µs | 485 µs | 488 µs | median | 496 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 538 µs | 536 µs | 539 µs | median | 496 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads4"></a>verify-time | 179 µs | 179 µs | 180 µs | median | 992 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 182 µs | 180 µs | 185 µs | median | 992 |

<a id="t25-n37-f12-library-commonware-keys-cached"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-commonware-keys-cached"></a>cpu-verify-vote | 43.1 µs | 43 µs | 43.3 µs | median | 3968 |

<a id="t25-n37-f12-library-commonware"></a>

## t = 25, n = 37, f = 12, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-commonware"></a>cert-bytes | 1.61 kB | 1.61 kB | 1.61 kB | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-commonware"></a>cpu-assemble | 1.11 µs | 1.11 µs | 1.12 µs | median | 126976 |
| <a id="cpu-sign-vote-t25-n37-f12-library-commonware"></a>cpu-sign-vote | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t25-n37-f12-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |

<a id="t34-n50-f16-group-costs"></a>

## t = 34, n = 50, f = 16, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t34-n50-f16-group-costs"></a>cost-assemble | 3.65 µs | 3.65 µs | 3.65 µs | median | 1 |
| <a id="cost-check-t34-n50-f16-group-costs"></a>cost-check | 679 µs | 679 µs | 679 µs | median | 1 |
| <a id="cost-form-t34-n50-f16-group-costs"></a>cost-form | 39.9 µs | 39.9 µs | 39.9 µs | median | 1 |
| <a id="cost-form-vote-t34-n50-f16-group-costs"></a>cost-form-vote | 19.3 µs | 19.3 µs | 19.3 µs | median | 1 |
| <a id="cost-hash-t34-n50-f16-group-costs"></a>cost-hash | 672 µs | 672 µs | 672 µs | median | 1 |
| <a id="cost-later-check-t34-n50-f16-group-costs"></a>cost-later-check | 680 µs | 680 µs | 680 µs | median | 1 |
| <a id="cost-later-form-t34-n50-f16-group-costs"></a>cost-later-form | 41.9 µs | 41.9 µs | 41.9 µs | median | 1 |
| <a id="cost-later-form-vote-t34-n50-f16-group-costs"></a>cost-later-form-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-sign-t34-n50-f16-group-costs"></a>cost-sign | 18.7 µs | 18.7 µs | 18.7 µs | median | 1 |
| <a id="cost-single-t34-n50-f16-group-costs"></a>cost-single | 46.5 µs | 46.5 µs | 46.5 µs | median | 1 |
| <a id="cost-vote-t34-n50-f16-group-costs"></a>cost-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-votes-t34-n50-f16-group-costs"></a>cost-votes | 38 µs | 38 µs | 38 µs | median | 1 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.47 | 9.47 | 9.47 | median | 285 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 10.7 | 10.7 | 10.7 | median | 285 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 368 kB | 368 kB | 368 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 354 kB | 354 kB | 354 kB | median | 285 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 12.8 kB | 12.8 kB | 12.8 kB | median | 285 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.278 | 0.278 | 0.278 | median | 285 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 6.79 ms | 6.79 ms | 6.79 ms | median | 285 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.871 | 0.871 | 0.871 | median | 285 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.15 | 1.15 | 1.15 | median | 285 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 378 kB | 378 kB | 378 kB | median | 285 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 158 ms | 158 ms | 158 ms | median | 285 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 285 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.4 | 6.4 | 6.4 | median | 192 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 3.51 | 3.51 | 3.51 | median | 192 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 465 kB | 464 kB | 465 kB | median | 192 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 98.5 kB | 98.5 kB | 98.5 kB | median | 192 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 353 kB | 353 kB | 353 kB | median | 192 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 12.7 kB | 12.7 kB | 12.7 kB | median | 192 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.289 | 0.289 | 0.289 | median | 192 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 7.2 ms | 7.2 ms | 7.2 ms | median | 192 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.929 | 0.929 | 0.929 | median | 192 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.05 | 1.05 | 1.05 | median | 192 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 475 kB | 475 kB | 475 kB | median | 192 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 209 ms | 209 ms | 209 ms | median | 192 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 209 ms | 209 ms | 209 ms | median | 192 |

<a id="t43-n64-f21-group-costs"></a>

## t = 43, n = 64, f = 21, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t43-n64-f21-group-costs"></a>cost-assemble | 4.29 µs | 4.29 µs | 4.29 µs | median | 1 |
| <a id="cost-check-t43-n64-f21-group-costs"></a>cost-check | 858 µs | 858 µs | 858 µs | median | 1 |
| <a id="cost-form-t43-n64-f21-group-costs"></a>cost-form | 41.9 µs | 41.9 µs | 41.9 µs | median | 1 |
| <a id="cost-form-vote-t43-n64-f21-group-costs"></a>cost-form-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-hash-t43-n64-f21-group-costs"></a>cost-hash | 672 µs | 672 µs | 672 µs | median | 1 |
| <a id="cost-later-check-t43-n64-f21-group-costs"></a>cost-later-check | 857 µs | 857 µs | 857 µs | median | 1 |
| <a id="cost-later-form-t43-n64-f21-group-costs"></a>cost-later-form | 42.5 µs | 42.5 µs | 42.5 µs | median | 1 |
| <a id="cost-later-form-vote-t43-n64-f21-group-costs"></a>cost-later-form-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-sign-t43-n64-f21-group-costs"></a>cost-sign | 18.4 µs | 18.4 µs | 18.4 µs | median | 1 |
| <a id="cost-single-t43-n64-f21-group-costs"></a>cost-single | 46.4 µs | 46.4 µs | 46.4 µs | median | 1 |
| <a id="cost-vote-t43-n64-f21-group-costs"></a>cost-vote | 19 µs | 19 µs | 19 µs | median | 1 |
| <a id="cost-votes-t43-n64-f21-group-costs"></a>cost-votes | 37.1 µs | 37.1 µs | 37.1 µs | median | 1 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads1"></a>verify-time | 836 µs | 832 µs | 837 µs | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 928 µs | 924 µs | 929 µs | median | 248 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads4"></a>verify-time | 284 µs | 282 µs | 287 µs | median | 992 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 284 µs | 283 µs | 286 µs | median | 992 |

<a id="t43-n64-f21-library-commonware-keys-cached"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-commonware-keys-cached"></a>cpu-verify-vote | 43.4 µs | 43.3 µs | 43.6 µs | median | 3968 |

<a id="t43-n64-f21-library-commonware"></a>

## t = 43, n = 64, f = 21, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-commonware"></a>cert-bytes | 2.77 kB | 2.77 kB | 2.77 kB | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-commonware"></a>cpu-assemble | 1.99 µs | 1.98 µs | 1.99 µs | median | 63488 |
| <a id="cpu-sign-vote-t43-n64-f21-library-commonware"></a>cpu-sign-vote | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t43-n64-f21-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.99 | 8.99 | 8.99 | median | 270 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 16.5 | 16.5 | 16.5 | median | 270 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 878 kB | 878 kB | 878 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 857 kB | 857 kB | 857 kB | median | 270 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 19.9 kB | 19.9 kB | 19.9 kB | median | 270 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.314 | 0.314 | 0.314 | median | 270 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 11.1 ms | 11.1 ms | 11.1 ms | median | 270 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.855 | 0.855 | 0.855 | median | 270 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.17 | 1.17 | 1.17 | median | 270 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 894 kB | 894 kB | 894 kB | median | 270 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 167 ms | 167 ms | 167 ms | median | 270 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 167 ms | 167 ms | 167 ms | median | 270 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 5.29 | 5.28 | 5.29 | median | 159 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 6.51 | 6.51 | 6.51 | median | 159 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 982 kB | 982 kB | 982 kB | median | 159 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 99.4 kB | 99.4 kB | 99.4 kB | median | 159 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 863 kB | 863 kB | 863 kB | median | 159 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 19.9 kB | 19.9 kB | 20 kB | median | 159 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.332 | 0.332 | 0.332 | median | 159 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 11.9 ms | 11.9 ms | 11.9 ms | median | 159 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.927 | 0.927 | 0.927 | median | 159 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.05 | 1.05 | 1.05 | median | 159 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 998 kB | 998 kB | 998 kB | median | 159 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 244 ms | 244 ms | 244 ms | median | 159 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 245 ms | 245 ms | 245 ms | median | 159 |

<a id="t67-n100-f33-group-costs"></a>

## t = 67, n = 100, f = 33, group = costs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t67-n100-f33-group-costs"></a>cost-assemble | 6.34 µs | 6.34 µs | 6.34 µs | median | 1 |
| <a id="cost-check-t67-n100-f33-group-costs"></a>cost-check | 1.27 ms | 1.27 ms | 1.27 ms | median | 1 |
| <a id="cost-form-t67-n100-f33-group-costs"></a>cost-form | 45.5 µs | 45.5 µs | 45.5 µs | median | 1 |
| <a id="cost-form-vote-t67-n100-f33-group-costs"></a>cost-form-vote | 19 µs | 19 µs | 19 µs | median | 1 |
| <a id="cost-hash-t67-n100-f33-group-costs"></a>cost-hash | 674 µs | 674 µs | 674 µs | median | 1 |
| <a id="cost-later-check-t67-n100-f33-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t67-n100-f33-group-costs"></a>cost-later-form | 46.8 µs | 46.8 µs | 46.8 µs | median | 1 |
| <a id="cost-later-form-vote-t67-n100-f33-group-costs"></a>cost-later-form-vote | 19.1 µs | 19.1 µs | 19.1 µs | median | 1 |
| <a id="cost-sign-t67-n100-f33-group-costs"></a>cost-sign | 18.3 µs | 18.3 µs | 18.3 µs | median | 1 |
| <a id="cost-single-t67-n100-f33-group-costs"></a>cost-single | 46.9 µs | 46.9 µs | 46.9 µs | median | 1 |
| <a id="cost-vote-t67-n100-f33-group-costs"></a>cost-vote | 18.8 µs | 18.8 µs | 18.8 µs | median | 1 |
| <a id="cost-votes-t67-n100-f33-group-costs"></a>cost-votes | 39.4 µs | 39.4 µs | 39.4 µs | median | 1 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads1"></a>verify-time | 1.3 ms | 1.29 ms | 1.3 ms | median | 124 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 1.45 ms | 1.44 ms | 1.45 ms | median | 124 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads4"></a>verify-time | 417 µs | 416 µs | 418 µs | median | 496 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 414 µs | 411 µs | 417 µs | median | 496 |

<a id="t67-n100-f33-library-commonware-keys-cached"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-commonware-keys-cached"></a>cpu-verify-vote | 44.2 µs | 44.1 µs | 44.4 µs | median | 3968 |

<a id="t67-n100-f33-library-commonware"></a>

## t = 67, n = 100, f = 33, library = commonware

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-commonware"></a>cert-bytes | 4.31 kB | 4.31 kB | 4.31 kB | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-commonware"></a>cpu-assemble | 3.03 µs | 3.02 µs | 3.03 µs | median | 63488 |
| <a id="cpu-sign-vote-t67-n100-f33-library-commonware"></a>cpu-sign-vote | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t67-n100-f33-library-commonware"></a>vote-bytes | 64 B | 64 B | 64 B | mean | 1 |
