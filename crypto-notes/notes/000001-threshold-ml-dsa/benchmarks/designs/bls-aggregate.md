# Measured costs: BLS aggregation

Not post-quantum. See the [page](../../ideas/ground/yardsticks.md), [yardsticks](../../code/yardsticks), [chain-sim](../../commonware/sim), [chain-scheme](../../commonware/scheme).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh yardsticks 2-of-3 3-of-5 7-of-10 17-of-25` | measured, 4 | `3d415c4da0ff` |  |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 17-of-25 7-of-10 3-of-4` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-scheme` | measured, 4 | `1c7a04e568df` |  |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 34-of-50` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=1000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=100000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=bls-aggregate` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-10"></a>10 | `taskset -c 0-3 bash code/bench.sh yardsticks 67-of-100` | measured, 4 | `3d415c4da0ff` |  |
| <a id="run-11"></a>11 | `taskset -c 0-3 bash code/bench.sh yardsticks 171-of-256 683-of-1024 4032-of-4032` | measured, 4 | `3d415c4da0ff` |  |
| <a id="run-12"></a>12 | `taskset -c 0-3 bash code/bench.sh yardsticks 10923-of-16128` | measured, 4 | `3d415c4da0ff` |  |

<a id="t2-n3-f1-variant-min-pk-keys-cached-messages-each"></a>

## t = 2, n = 3, f = 1, variant = min-pk, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-variant-min-pk-keys-cached-messages-each"></a>verify-time | 1.54 ms | 1.54 ms | 1.54 ms | median | 124 |

<a id="t2-n3-f1-variant-min-sig-keys-cached-messages-each"></a>

## t = 2, n = 3, f = 1, variant = min-sig, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-variant-min-sig-keys-cached-messages-each"></a>verify-time | 1.25 ms | 1.25 ms | 1.26 ms | median | 124 |

<a id="t2-n3-f1-variant-min-pk-keys-cached"></a>

## t = 2, n = 3, f = 1, variant = min-pk, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-variant-min-pk-keys-cached"></a>verify-time | 1.08 ms | 1.08 ms | 1.08 ms | median | 248 |

<a id="t2-n3-f1-variant-min-sig-keys-cached"></a>

## t = 2, n = 3, f = 1, variant = min-sig, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-variant-min-sig-keys-cached"></a>verify-time | 926 µs | 925 µs | 927 µs | median | 248 |

<a id="t2-n3-f1-variant-min-pk-messages-each"></a>

## t = 2, n = 3, f = 1, variant = min-pk, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-pk-messages-each"></a>cpu-coordinator | 1.62 ms | 1.62 ms | 1.62 ms | median | 50 |
| <a id="verify-bytes-t2-n3-f1-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-pk-messages-each"></a>verify-time | 1.67 ms | 1.67 ms | 1.67 ms | median | 124 |

<a id="t2-n3-f1-variant-min-sig-messages-each"></a>

## t = 2, n = 3, f = 1, variant = min-sig, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-sig-messages-each"></a>cpu-coordinator | 1.3 ms | 1.3 ms | 1.3 ms | median | 50 |
| <a id="verify-bytes-t2-n3-f1-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-sig-messages-each"></a>verify-time | 1.43 ms | 1.43 ms | 1.43 ms | median | 124 |

<a id="t2-n3-f1-variant-min-pk"></a>

## t = 2, n = 3, f = 1, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t2-n3-f1-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t2-n3-f1-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t2-n3-f1-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-later | 64 B | 64 B | 64 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-variant-min-pk"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-pk"></a>cpu-coordinator | 1.16 ms | 1.16 ms | 1.16 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-variant-min-pk"></a>cpu-coordinator-keygen | 2.72 ms | 2.72 ms | 2.73 ms | median | 7 |
| <a id="cpu-coordinator-online-t2-n3-f1-variant-min-pk"></a>cpu-coordinator-online | 1.16 ms | 1.16 ms | 1.16 ms | median | 350 |
| <a id="cpu-party-t2-n3-f1-variant-min-pk"></a>cpu-party | 392 µs | 390 µs | 392 µs | median | 350 |
| <a id="cpu-party-keygen-t2-n3-f1-variant-min-pk"></a>cpu-party-keygen | 585 µs | 582 µs | 593 µs | median | 7 |
| <a id="cpu-party-mean-t2-n3-f1-variant-min-pk"></a>cpu-party-mean | 386 µs | 385 µs | 386 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-variant-min-pk"></a>cpu-party-mean-keygen | 575 µs | 574 µs | 584 µs | median | 7 |
| <a id="cpu-party-mean-online-t2-n3-f1-variant-min-pk"></a>cpu-party-mean-online | 386 µs | 385 µs | 386 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-variant-min-pk"></a>cpu-party-online | 392 µs | 390 µs | 392 µs | median | 350 |
| <a id="in-bytes-keygen-t2-n3-f1-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t2-n3-f1-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t2-n3-f1-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t2-n3-f1-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-variant-min-pk"></a>verify-bytes | 97 B | 97 B | 97 B | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-variant-min-pk"></a>verify-bytes-first | 529 B | 529 B | 529 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-pk"></a>verify-time | 1.18 ms | 1.18 ms | 1.18 ms | median | 248 |
| <a id="verify-time-first-t2-n3-f1-variant-min-pk"></a>verify-time-first | 3.76 ms | 3.76 ms | 3.77 ms | median | 31 |
| <a id="wall-t2-n3-f1-variant-min-pk"></a>wall | 1.55 ms | 1.55 ms | 1.56 ms | median | 350 |
| <a id="wall-first-t2-n3-f1-variant-min-pk"></a>wall-first | 1.57 ms | 1.55 ms | 1.58 ms | median | 7 |
| <a id="wall-keygen-t2-n3-f1-variant-min-pk"></a>wall-keygen | 3.3 ms | 3.3 ms | 3.33 ms | median | 7 |
| <a id="wall-online-t2-n3-f1-variant-min-pk"></a>wall-online | 1.55 ms | 1.55 ms | 1.56 ms | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-variant-min-pk"></a>wall-online-p90 | 1.57 ms | 1.55 ms | 1.59 ms | p90 | 350 |

<a id="t2-n3-f1-variant-min-sig"></a>

## t = 2, n = 3, f = 1, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t2-n3-f1-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t2-n3-f1-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t2-n3-f1-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-later | 64 B | 64 B | 64 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-variant-min-sig"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-variant-min-sig"></a>cpu-coordinator | 970 µs | 969 µs | 971 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-variant-min-sig"></a>cpu-coordinator-keygen | 2.15 ms | 2.15 ms | 2.15 ms | median | 7 |
| <a id="cpu-coordinator-online-t2-n3-f1-variant-min-sig"></a>cpu-coordinator-online | 970 µs | 969 µs | 971 µs | median | 350 |
| <a id="cpu-party-t2-n3-f1-variant-min-sig"></a>cpu-party | 169 µs | 169 µs | 170 µs | median | 350 |
| <a id="cpu-party-keygen-t2-n3-f1-variant-min-sig"></a>cpu-party-keygen | 543 µs | 539 µs | 548 µs | median | 7 |
| <a id="cpu-party-mean-t2-n3-f1-variant-min-sig"></a>cpu-party-mean | 165 µs | 164 µs | 165 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-variant-min-sig"></a>cpu-party-mean-keygen | 535 µs | 534 µs | 536 µs | median | 7 |
| <a id="cpu-party-mean-online-t2-n3-f1-variant-min-sig"></a>cpu-party-mean-online | 165 µs | 164 µs | 165 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-variant-min-sig"></a>cpu-party-online | 169 µs | 169 µs | 170 µs | median | 350 |
| <a id="in-bytes-keygen-t2-n3-f1-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t2-n3-f1-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t2-n3-f1-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t2-n3-f1-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-variant-min-sig"></a>verify-bytes | 49 B | 49 B | 49 B | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-variant-min-sig"></a>verify-bytes-first | 481 B | 481 B | 481 B | mean | 1 |
| <a id="verify-time-t2-n3-f1-variant-min-sig"></a>verify-time | 1.08 ms | 1.08 ms | 1.08 ms | median | 248 |
| <a id="verify-time-first-t2-n3-f1-variant-min-sig"></a>verify-time-first | 3.06 ms | 3.05 ms | 3.06 ms | median | 31 |
| <a id="wall-t2-n3-f1-variant-min-sig"></a>wall | 1.14 ms | 1.14 ms | 1.14 ms | median | 350 |
| <a id="wall-first-t2-n3-f1-variant-min-sig"></a>wall-first | 1.14 ms | 1.14 ms | 1.14 ms | median | 7 |
| <a id="wall-keygen-t2-n3-f1-variant-min-sig"></a>wall-keygen | 2.7 ms | 2.69 ms | 2.7 ms | median | 7 |
| <a id="wall-online-t2-n3-f1-variant-min-sig"></a>wall-online | 1.14 ms | 1.14 ms | 1.14 ms | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-variant-min-sig"></a>wall-online-p90 | 1.15 ms | 1.14 ms | 1.19 ms | p90 | 350 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.78 | 9.77 | 9.78 | median | 294 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.786 | 0.784 | 0.786 | median | 294 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 1.9 kB | 1.9 kB | 1.9 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 835 B | 834 B | 835 B | median | 294 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 559 B | 559 B | 559 B | median | 294 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 511 B | 511 B | 511 B | median | 294 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.593 | 0.593 | 0.594 | median | 294 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 2.82 ms | 2.82 ms | 2.82 ms | median | 294 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.984 | 0.984 | 0.985 | median | 294 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 294 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 2.4 kB | 2.4 kB | 2.41 kB | median | 294 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 154 ms | 154 ms | 154 ms | median | 294 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 155 ms | 155 ms | 155 ms | median | 294 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.6 | 9.6 | 9.61 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.992 | 0.992 | 0.992 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 76.1 kB | 76.1 kB | 76.1 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 75.1 kB | 75 kB | 75.1 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 558 B | 558 B | 558 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 510 B | 510 B | 510 B | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.61 | 0.609 | 0.61 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 2.99 ms | 2.99 ms | 2.99 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.987 | 0.987 | 0.988 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 76.6 kB | 76.6 kB | 76.6 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 156 ms | 156 ms | 156 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 288 |

<a id="t3-n4-f1-group-costs"></a>

## t = 3, n = 4, f = 1, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t3-n4-f1-group-costs"></a>cost-assemble | 3.02 µs | 3.02 µs | 3.02 µs | median | 1 |
| <a id="cost-check-t3-n4-f1-group-costs"></a>cost-check | 929 µs | 929 µs | 929 µs | median | 1 |
| <a id="cost-form-t3-n4-f1-group-costs"></a>cost-form | 872 µs | 872 µs | 872 µs | median | 1 |
| <a id="cost-form-vote-t3-n4-f1-group-costs"></a>cost-form-vote | 62.7 µs | 62.7 µs | 62.7 µs | median | 1 |
| <a id="cost-hash-t3-n4-f1-group-costs"></a>cost-hash | 652 µs | 652 µs | 652 µs | median | 1 |
| <a id="cost-later-check-t3-n4-f1-group-costs"></a>cost-later-check | 927 µs | 927 µs | 927 µs | median | 1 |
| <a id="cost-later-form-t3-n4-f1-group-costs"></a>cost-later-form | 875 µs | 875 µs | 875 µs | median | 1 |
| <a id="cost-later-form-vote-t3-n4-f1-group-costs"></a>cost-later-form-vote | 61.8 µs | 61.8 µs | 61.8 µs | median | 1 |
| <a id="cost-sign-t3-n4-f1-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t3-n4-f1-group-costs"></a>cost-single | 922 µs | 922 µs | 922 µs | median | 1 |
| <a id="cost-vote-t3-n4-f1-group-costs"></a>cost-vote | 145 µs | 145 µs | 145 µs | median | 1 |
| <a id="cost-votes-t3-n4-f1-group-costs"></a>cost-votes | 1.02 ms | 1.02 ms | 1.02 ms | median | 1 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads1"></a>verify-time | 928 µs | 927 µs | 929 µs | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 1.06 ms | 1.06 ms | 1.06 ms | median | 248 |

<a id="t3-n4-f1-library-commonware-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-commonware-keys-cached-threads4"></a>verify-time | 927 µs | 926 µs | 928 µs | median | 248 |
| <a id="wall-form-notarization-t3-n4-f1-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 954 µs | 953 µs | 955 µs | median | 248 |

<a id="t3-n4-f1-library-commonware-keys-cached"></a>

## t = 3, n = 4, f = 1, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-commonware-keys-cached"></a>cpu-verify-vote | 921 µs | 920 µs | 923 µs | median | 248 |

<a id="t3-n4-f1-library-commonware"></a>

## t = 3, n = 4, f = 1, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-commonware"></a>cert-bytes | 57 B | 57 B | 57 B | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-commonware"></a>cpu-assemble | 2.4 µs | 2.4 µs | 2.4 µs | median | 126976 |
| <a id="cpu-sign-vote-t3-n4-f1-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t3-n4-f1-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t3-n5-f2-variant-min-pk-keys-cached-messages-each"></a>

## t = 3, n = 5, f = 2, variant = min-pk, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-variant-min-pk-keys-cached-messages-each"></a>verify-time | 1.91 ms | 1.91 ms | 1.91 ms | median | 124 |

<a id="t3-n5-f2-variant-min-sig-keys-cached-messages-each"></a>

## t = 3, n = 5, f = 2, variant = min-sig, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-variant-min-sig-keys-cached-messages-each"></a>verify-time | 1.49 ms | 1.49 ms | 1.5 ms | median | 124 |

<a id="t3-n5-f2-variant-min-pk-keys-cached"></a>

## t = 3, n = 5, f = 2, variant = min-pk, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-variant-min-pk-keys-cached"></a>verify-time | 1.08 ms | 1.08 ms | 1.08 ms | median | 248 |

<a id="t3-n5-f2-variant-min-sig-keys-cached"></a>

## t = 3, n = 5, f = 2, variant = min-sig, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-variant-min-sig-keys-cached"></a>verify-time | 928 µs | 927 µs | 928 µs | median | 248 |

<a id="t3-n5-f2-variant-min-pk-messages-each"></a>

## t = 3, n = 5, f = 2, variant = min-pk, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-pk-messages-each"></a>cpu-coordinator | 2.04 ms | 2.04 ms | 2.04 ms | median | 50 |
| <a id="verify-bytes-t3-n5-f2-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-pk-messages-each"></a>verify-time | 2.1 ms | 2.1 ms | 2.1 ms | median | 124 |

<a id="t3-n5-f2-variant-min-sig-messages-each"></a>

## t = 3, n = 5, f = 2, variant = min-sig, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-sig-messages-each"></a>cpu-coordinator | 1.56 ms | 1.56 ms | 1.56 ms | median | 50 |
| <a id="verify-bytes-t3-n5-f2-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-sig-messages-each"></a>verify-time | 1.76 ms | 1.76 ms | 1.76 ms | median | 124 |

<a id="t3-n5-f2-variant-min-pk"></a>

## t = 3, n = 5, f = 2, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t3-n5-f2-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t3-n5-f2-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t3-n5-f2-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-variant-min-pk"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-pk"></a>cpu-coordinator | 1.2 ms | 1.2 ms | 1.2 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-variant-min-pk"></a>cpu-coordinator-keygen | 4.04 ms | 4.04 ms | 4.04 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-variant-min-pk"></a>cpu-coordinator-online | 1.2 ms | 1.2 ms | 1.2 ms | median | 350 |
| <a id="cpu-party-t3-n5-f2-variant-min-pk"></a>cpu-party | 393 µs | 393 µs | 394 µs | median | 350 |
| <a id="cpu-party-keygen-t3-n5-f2-variant-min-pk"></a>cpu-party-keygen | 603 µs | 596 µs | 605 µs | median | 7 |
| <a id="cpu-party-mean-t3-n5-f2-variant-min-pk"></a>cpu-party-mean | 385 µs | 385 µs | 386 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-variant-min-pk"></a>cpu-party-mean-keygen | 583 µs | 582 µs | 583 µs | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-variant-min-pk"></a>cpu-party-mean-online | 385 µs | 385 µs | 386 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-variant-min-pk"></a>cpu-party-online | 393 µs | 393 µs | 394 µs | median | 350 |
| <a id="in-bytes-keygen-t3-n5-f2-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t3-n5-f2-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t3-n5-f2-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t3-n5-f2-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-variant-min-pk"></a>verify-bytes | 97 B | 97 B | 97 B | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-variant-min-pk"></a>verify-bytes-first | 817 B | 817 B | 817 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-pk"></a>verify-time | 1.19 ms | 1.19 ms | 1.19 ms | median | 248 |
| <a id="verify-time-first-t3-n5-f2-variant-min-pk"></a>verify-time-first | 5.07 ms | 5.06 ms | 5.07 ms | median | 31 |
| <a id="wall-t3-n5-f2-variant-min-pk"></a>wall | 1.6 ms | 1.59 ms | 1.6 ms | median | 350 |
| <a id="wall-first-t3-n5-f2-variant-min-pk"></a>wall-first | 1.6 ms | 1.6 ms | 1.61 ms | median | 7 |
| <a id="wall-keygen-t3-n5-f2-variant-min-pk"></a>wall-keygen | 4.64 ms | 4.64 ms | 4.65 ms | median | 7 |
| <a id="wall-online-t3-n5-f2-variant-min-pk"></a>wall-online | 1.6 ms | 1.59 ms | 1.6 ms | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-variant-min-pk"></a>wall-online-p90 | 1.61 ms | 1.59 ms | 1.64 ms | p90 | 350 |

<a id="t3-n5-f2-variant-min-sig"></a>

## t = 3, n = 5, f = 2, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t3-n5-f2-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t3-n5-f2-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t3-n5-f2-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-variant-min-sig"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-variant-min-sig"></a>cpu-coordinator | 987 µs | 987 µs | 988 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-variant-min-sig"></a>cpu-coordinator-keygen | 3.13 ms | 3.12 ms | 3.13 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-variant-min-sig"></a>cpu-coordinator-online | 987 µs | 987 µs | 988 µs | median | 350 |
| <a id="cpu-party-t3-n5-f2-variant-min-sig"></a>cpu-party | 168 µs | 168 µs | 169 µs | median | 350 |
| <a id="cpu-party-keygen-t3-n5-f2-variant-min-sig"></a>cpu-party-keygen | 551 µs | 540 µs | 554 µs | median | 7 |
| <a id="cpu-party-mean-t3-n5-f2-variant-min-sig"></a>cpu-party-mean | 163 µs | 163 µs | 163 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-variant-min-sig"></a>cpu-party-mean-keygen | 533 µs | 531 µs | 533 µs | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-variant-min-sig"></a>cpu-party-mean-online | 163 µs | 163 µs | 163 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-variant-min-sig"></a>cpu-party-online | 168 µs | 168 µs | 169 µs | median | 350 |
| <a id="in-bytes-keygen-t3-n5-f2-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t3-n5-f2-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t3-n5-f2-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t3-n5-f2-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-variant-min-sig"></a>verify-bytes | 49 B | 49 B | 49 B | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-variant-min-sig"></a>verify-bytes-first | 769 B | 769 B | 769 B | mean | 1 |
| <a id="verify-time-t3-n5-f2-variant-min-sig"></a>verify-time | 1.11 ms | 1.11 ms | 1.11 ms | median | 248 |
| <a id="verify-time-first-t3-n5-f2-variant-min-sig"></a>verify-time-first | 4.03 ms | 4.02 ms | 4.03 ms | median | 31 |
| <a id="wall-t3-n5-f2-variant-min-sig"></a>wall | 1.16 ms | 1.16 ms | 1.16 ms | median | 350 |
| <a id="wall-first-t3-n5-f2-variant-min-sig"></a>wall-first | 1.16 ms | 1.16 ms | 1.17 ms | median | 7 |
| <a id="wall-keygen-t3-n5-f2-variant-min-sig"></a>wall-keygen | 3.67 ms | 3.66 ms | 3.69 ms | median | 7 |
| <a id="wall-online-t3-n5-f2-variant-min-sig"></a>wall-online | 1.16 ms | 1.16 ms | 1.16 ms | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-variant-min-sig"></a>wall-online-p90 | 1.17 ms | 1.16 ms | 1.19 ms | p90 | 350 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.66 | 9.66 | 9.67 | median | 291 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.734 | 0.734 | 0.734 | median | 291 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 4.23 kB | 4.23 kB | 4.24 kB | median | 291 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1 kB | 1 kB | 1 kB | median | 291 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.7 kB | 1.7 kB | 1.7 kB | median | 291 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.54 kB | 1.53 kB | 1.54 kB | median | 291 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.547 | 0.546 | 0.547 | median | 291 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.75 ms | 3.75 ms | 3.76 ms | median | 291 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.972 | 0.972 | 0.972 | median | 291 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 291 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 5.69 kB | 5.69 kB | 5.69 kB | median | 291 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 155 ms | 155 ms | 155 ms | median | 291 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 291 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.1 | 9.09 | 9.1 | median | 273 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.98 | 0.98 | 0.981 | median | 273 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 93.4 kB | 93.3 kB | 93.4 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 90.1 kB | 90.1 kB | 90.2 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 1.69 kB | 1.69 kB | 1.69 kB | median | 273 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 1.53 kB | 1.53 kB | 1.53 kB | median | 273 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.56 | 0.56 | 0.56 | median | 273 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 3.99 ms | 3.99 ms | 3.99 ms | median | 273 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.982 | 0.982 | 0.982 | median | 273 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.02 | 1.01 | 1.02 | median | 273 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 94.8 kB | 94.8 kB | 94.8 kB | median | 273 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 162 ms | 162 ms | 162 ms | median | 273 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 273 |

<a id="t7-n10-f3-group-costs"></a>

## t = 7, n = 10, f = 3, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t7-n10-f3-group-costs"></a>cost-assemble | 6.26 µs | 6.26 µs | 6.26 µs | median | 1 |
| <a id="cost-check-t7-n10-f3-group-costs"></a>cost-check | 934 µs | 934 µs | 934 µs | median | 1 |
| <a id="cost-form-t7-n10-f3-group-costs"></a>cost-form | 883 µs | 883 µs | 883 µs | median | 1 |
| <a id="cost-form-vote-t7-n10-f3-group-costs"></a>cost-form-vote | 65.3 µs | 65.3 µs | 65.3 µs | median | 1 |
| <a id="cost-hash-t7-n10-f3-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t7-n10-f3-group-costs"></a>cost-later-check | 936 µs | 936 µs | 936 µs | median | 1 |
| <a id="cost-later-form-t7-n10-f3-group-costs"></a>cost-later-form | 882 µs | 882 µs | 882 µs | median | 1 |
| <a id="cost-later-form-vote-t7-n10-f3-group-costs"></a>cost-later-form-vote | 63.9 µs | 63.9 µs | 63.9 µs | median | 1 |
| <a id="cost-sign-t7-n10-f3-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t7-n10-f3-group-costs"></a>cost-single | 925 µs | 925 µs | 925 µs | median | 1 |
| <a id="cost-vote-t7-n10-f3-group-costs"></a>cost-vote | 149 µs | 149 µs | 149 µs | median | 1 |
| <a id="cost-votes-t7-n10-f3-group-costs"></a>cost-votes | 1.02 ms | 1.02 ms | 1.02 ms | median | 1 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads1"></a>verify-time | 936 µs | 936 µs | 937 µs | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 1.33 ms | 1.33 ms | 1.33 ms | median | 124 |

<a id="t7-n10-f3-library-commonware-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-commonware-keys-cached-threads4"></a>verify-time | 936 µs | 935 µs | 937 µs | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.04 ms | 1.03 ms | 1.04 ms | median | 248 |

<a id="t7-n10-f3-library-commonware-keys-cached"></a>

## t = 7, n = 10, f = 3, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-commonware-keys-cached"></a>cpu-verify-vote | 923 µs | 921 µs | 923 µs | median | 248 |

<a id="t7-n10-f3-library-commonware"></a>

## t = 7, n = 10, f = 3, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-commonware"></a>cert-bytes | 58 B | 58 B | 58 B | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-commonware"></a>cpu-assemble | 5.51 µs | 5.5 µs | 5.51 µs | median | 31744 |
| <a id="cpu-sign-vote-t7-n10-f3-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t7-n10-f3-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t7-n10-f6-variant-min-pk-keys-cached-messages-each"></a>

## t = 7, n = 10, f = 6, variant = min-pk, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-variant-min-pk-keys-cached-messages-each"></a>verify-time | 3.39 ms | 3.39 ms | 3.4 ms | median | 62 |

<a id="t7-n10-f6-variant-min-sig-keys-cached-messages-each"></a>

## t = 7, n = 10, f = 6, variant = min-sig, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-variant-min-sig-keys-cached-messages-each"></a>verify-time | 2.46 ms | 2.46 ms | 2.46 ms | median | 124 |

<a id="t7-n10-f6-variant-min-pk-keys-cached"></a>

## t = 7, n = 10, f = 6, variant = min-pk, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-variant-min-pk-keys-cached"></a>verify-time | 1.08 ms | 1.08 ms | 1.08 ms | median | 248 |

<a id="t7-n10-f6-variant-min-sig-keys-cached"></a>

## t = 7, n = 10, f = 6, variant = min-sig, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-variant-min-sig-keys-cached"></a>verify-time | 935 µs | 934 µs | 936 µs | median | 248 |

<a id="t7-n10-f6-variant-min-pk-messages-each"></a>

## t = 7, n = 10, f = 6, variant = min-pk, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-pk-messages-each"></a>cpu-coordinator | 3.66 ms | 3.66 ms | 3.66 ms | median | 50 |
| <a id="verify-bytes-t7-n10-f6-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-pk-messages-each"></a>verify-time | 3.84 ms | 3.84 ms | 3.84 ms | median | 62 |

<a id="t7-n10-f6-variant-min-sig-messages-each"></a>

## t = 7, n = 10, f = 6, variant = min-sig, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-sig-messages-each"></a>cpu-coordinator | 2.59 ms | 2.59 ms | 2.59 ms | median | 50 |
| <a id="verify-bytes-t7-n10-f6-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-sig-messages-each"></a>verify-time | 3.07 ms | 3.07 ms | 3.08 ms | median | 62 |

<a id="t7-n10-f6-variant-min-pk"></a>

## t = 7, n = 10, f = 6, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t7-n10-f6-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t7-n10-f6-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t7-n10-f6-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t7-n10-f6-variant-min-pk"></a>coordinator-bytes-later | 224 B | 224 B | 224 B | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-variant-min-pk"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-pk"></a>cpu-coordinator | 1.33 ms | 1.33 ms | 1.34 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-variant-min-pk"></a>cpu-coordinator-keygen | 7.4 ms | 7.39 ms | 7.41 ms | median | 7 |
| <a id="cpu-coordinator-online-t7-n10-f6-variant-min-pk"></a>cpu-coordinator-online | 1.33 ms | 1.33 ms | 1.34 ms | median | 350 |
| <a id="cpu-party-t7-n10-f6-variant-min-pk"></a>cpu-party | 388 µs | 388 µs | 390 µs | median | 350 |
| <a id="cpu-party-keygen-t7-n10-f6-variant-min-pk"></a>cpu-party-keygen | 598 µs | 595 µs | 600 µs | median | 7 |
| <a id="cpu-party-mean-t7-n10-f6-variant-min-pk"></a>cpu-party-mean | 381 µs | 381 µs | 381 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-variant-min-pk"></a>cpu-party-mean-keygen | 575 µs | 574 µs | 575 µs | median | 7 |
| <a id="cpu-party-mean-online-t7-n10-f6-variant-min-pk"></a>cpu-party-mean-online | 381 µs | 381 µs | 381 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-variant-min-pk"></a>cpu-party-online | 388 µs | 388 µs | 390 µs | median | 350 |
| <a id="in-bytes-keygen-t7-n10-f6-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t7-n10-f6-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t7-n10-f6-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t7-n10-f6-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-variant-min-pk"></a>verify-bytes | 98 B | 98 B | 98 B | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-variant-min-pk"></a>verify-bytes-first | 1.54 kB | 1.54 kB | 1.54 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-pk"></a>verify-time | 1.26 ms | 1.26 ms | 1.26 ms | median | 124 |
| <a id="verify-time-first-t7-n10-f6-variant-min-pk"></a>verify-time-first | 8.43 ms | 8.42 ms | 8.44 ms | median | 31 |
| <a id="wall-t7-n10-f6-variant-min-pk"></a>wall | 1.73 ms | 1.73 ms | 1.73 ms | median | 350 |
| <a id="wall-first-t7-n10-f6-variant-min-pk"></a>wall-first | 1.73 ms | 1.73 ms | 1.74 ms | median | 7 |
| <a id="wall-keygen-t7-n10-f6-variant-min-pk"></a>wall-keygen | 8 ms | 7.98 ms | 8.01 ms | median | 7 |
| <a id="wall-online-t7-n10-f6-variant-min-pk"></a>wall-online | 1.73 ms | 1.73 ms | 1.73 ms | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-variant-min-pk"></a>wall-online-p90 | 1.74 ms | 1.73 ms | 1.8 ms | p90 | 350 |

<a id="t7-n10-f6-variant-min-sig"></a>

## t = 7, n = 10, f = 6, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t7-n10-f6-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t7-n10-f6-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t7-n10-f6-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t7-n10-f6-variant-min-sig"></a>coordinator-bytes-later | 224 B | 224 B | 224 B | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-variant-min-sig"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-variant-min-sig"></a>cpu-coordinator | 1.06 ms | 1.06 ms | 1.06 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-variant-min-sig"></a>cpu-coordinator-keygen | 5.66 ms | 5.66 ms | 5.67 ms | median | 7 |
| <a id="cpu-coordinator-online-t7-n10-f6-variant-min-sig"></a>cpu-coordinator-online | 1.06 ms | 1.06 ms | 1.06 ms | median | 350 |
| <a id="cpu-party-t7-n10-f6-variant-min-sig"></a>cpu-party | 168 µs | 168 µs | 169 µs | median | 350 |
| <a id="cpu-party-keygen-t7-n10-f6-variant-min-sig"></a>cpu-party-keygen | 553 µs | 541 µs | 560 µs | median | 7 |
| <a id="cpu-party-mean-t7-n10-f6-variant-min-sig"></a>cpu-party-mean | 161 µs | 161 µs | 161 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-variant-min-sig"></a>cpu-party-mean-keygen | 530 µs | 530 µs | 530 µs | median | 7 |
| <a id="cpu-party-mean-online-t7-n10-f6-variant-min-sig"></a>cpu-party-mean-online | 161 µs | 161 µs | 161 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-variant-min-sig"></a>cpu-party-online | 168 µs | 168 µs | 169 µs | median | 350 |
| <a id="in-bytes-keygen-t7-n10-f6-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t7-n10-f6-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t7-n10-f6-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t7-n10-f6-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-variant-min-sig"></a>verify-bytes | 50 B | 50 B | 50 B | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-variant-min-sig"></a>verify-bytes-first | 1.49 kB | 1.49 kB | 1.49 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-variant-min-sig"></a>verify-time | 1.25 ms | 1.24 ms | 1.25 ms | median | 124 |
| <a id="verify-time-first-t7-n10-f6-variant-min-sig"></a>verify-time-first | 6.55 ms | 6.54 ms | 6.56 ms | median | 31 |
| <a id="wall-t7-n10-f6-variant-min-sig"></a>wall | 1.24 ms | 1.24 ms | 1.24 ms | median | 350 |
| <a id="wall-first-t7-n10-f6-variant-min-sig"></a>wall-first | 1.23 ms | 1.23 ms | 1.24 ms | median | 7 |
| <a id="wall-keygen-t7-n10-f6-variant-min-sig"></a>wall-keygen | 6.21 ms | 6.2 ms | 6.23 ms | median | 7 |
| <a id="wall-online-t7-n10-f6-variant-min-sig"></a>wall-online | 1.24 ms | 1.24 ms | 1.24 ms | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-variant-min-sig"></a>wall-online-p90 | 1.25 ms | 1.23 ms | 1.28 ms | p90 | 350 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.5 | 9.5 | 9.5 | median | 284 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.705 | 0.704 | 0.706 | median | 284 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 9.75 kB | 9.73 kB | 9.75 kB | median | 284 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 284 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 4.61 kB | 4.6 kB | 4.61 kB | median | 284 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.08 kB | 4.07 kB | 4.08 kB | median | 284 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.493 | 0.492 | 0.493 | median | 284 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 6.09 ms | 6.07 ms | 6.09 ms | median | 284 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.945 | 0.945 | 0.945 | median | 284 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.06 | 1.06 | 1.06 | median | 284 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 13.6 kB | 13.5 kB | 13.6 kB | median | 284 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 158 ms | 158 ms | 158 ms | median | 284 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 284 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.11 | 8.11 | 8.11 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.962 | 0.962 | 0.962 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 105 kB | 105 kB | 105 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 96 kB | 96 kB | 96 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 4.6 kB | 4.6 kB | 4.61 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 4.08 kB | 4.08 kB | 4.08 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.504 | 0.504 | 0.504 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 6.38 ms | 6.38 ms | 6.38 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.966 | 0.966 | 0.966 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 109 kB | 109 kB | 109 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 176 ms | 176 ms | 176 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 176 ms | 176 ms | 176 ms | median | 243 |

<a id="t17-n25-f16-variant-min-pk-keys-cached-messages-each"></a>

## t = 17, n = 25, f = 16, variant = min-pk, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-variant-min-pk-keys-cached-messages-each"></a>verify-time | 7.18 ms | 7.18 ms | 7.19 ms | median | 31 |

<a id="t17-n25-f16-variant-min-sig-keys-cached-messages-each"></a>

## t = 17, n = 25, f = 16, variant = min-sig, keys = cached, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-variant-min-sig-keys-cached-messages-each"></a>verify-time | 4.94 ms | 4.94 ms | 4.95 ms | median | 62 |

<a id="t17-n25-f16-variant-min-pk-keys-cached"></a>

## t = 17, n = 25, f = 16, variant = min-pk, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-variant-min-pk-keys-cached"></a>verify-time | 1.09 ms | 1.09 ms | 1.09 ms | median | 248 |

<a id="t17-n25-f16-variant-min-sig-keys-cached"></a>

## t = 17, n = 25, f = 16, variant = min-sig, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-variant-min-sig-keys-cached"></a>verify-time | 954 µs | 952 µs | 954 µs | median | 248 |

<a id="t17-n25-f16-variant-min-pk-messages-each"></a>

## t = 17, n = 25, f = 16, variant = min-pk, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-pk-messages-each"></a>cpu-coordinator | 7.83 ms | 7.83 ms | 7.83 ms | median | 50 |
| <a id="verify-bytes-t17-n25-f16-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-pk-messages-each"></a>verify-time | 8.28 ms | 8.27 ms | 8.29 ms | median | 31 |

<a id="t17-n25-f16-variant-min-sig-messages-each"></a>

## t = 17, n = 25, f = 16, variant = min-sig, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-sig-messages-each"></a>cpu-coordinator | 5.25 ms | 5.25 ms | 5.25 ms | median | 50 |
| <a id="verify-bytes-t17-n25-f16-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-sig-messages-each"></a>verify-time | 6.43 ms | 6.42 ms | 6.44 ms | median | 31 |

<a id="t17-n25-f16-variant-min-pk"></a>

## t = 17, n = 25, f = 16, variant = min-pk

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t17-n25-f16-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t17-n25-f16-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t17-n25-f16-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t17-n25-f16-variant-min-pk"></a>coordinator-bytes-later | 544 B | 544 B | 544 B | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-variant-min-pk"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-pk"></a>cpu-coordinator | 1.68 ms | 1.68 ms | 1.68 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-variant-min-pk"></a>cpu-coordinator-keygen | 17.2 ms | 17.2 ms | 17.3 ms | median | 7 |
| <a id="cpu-coordinator-online-t17-n25-f16-variant-min-pk"></a>cpu-coordinator-online | 1.68 ms | 1.68 ms | 1.68 ms | median | 350 |
| <a id="cpu-party-t17-n25-f16-variant-min-pk"></a>cpu-party | 390 µs | 389 µs | 391 µs | median | 350 |
| <a id="cpu-party-keygen-t17-n25-f16-variant-min-pk"></a>cpu-party-keygen | 591 µs | 588 µs | 597 µs | median | 7 |
| <a id="cpu-party-mean-t17-n25-f16-variant-min-pk"></a>cpu-party-mean | 380 µs | 380 µs | 380 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-variant-min-pk"></a>cpu-party-mean-keygen | 571 µs | 571 µs | 572 µs | median | 7 |
| <a id="cpu-party-mean-online-t17-n25-f16-variant-min-pk"></a>cpu-party-mean-online | 380 µs | 380 µs | 380 µs | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-variant-min-pk"></a>cpu-party-online | 390 µs | 389 µs | 391 µs | median | 350 |
| <a id="in-bytes-keygen-t17-n25-f16-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t17-n25-f16-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t17-n25-f16-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t17-n25-f16-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-variant-min-pk"></a>verify-bytes | 100 B | 100 B | 100 B | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-variant-min-pk"></a>verify-bytes-first | 3.7 kB | 3.7 kB | 3.7 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-pk"></a>verify-time | 1.42 ms | 1.42 ms | 1.42 ms | median | 124 |
| <a id="verify-time-first-t17-n25-f16-variant-min-pk"></a>verify-time-first | 18.2 ms | 18.2 ms | 18.2 ms | median | 31 |
| <a id="wall-t17-n25-f16-variant-min-pk"></a>wall | 2.08 ms | 2.08 ms | 2.08 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-variant-min-pk"></a>wall-first | 2.08 ms | 2.08 ms | 2.09 ms | median | 7 |
| <a id="wall-keygen-t17-n25-f16-variant-min-pk"></a>wall-keygen | 17.8 ms | 17.8 ms | 17.8 ms | median | 7 |
| <a id="wall-online-t17-n25-f16-variant-min-pk"></a>wall-online | 2.08 ms | 2.08 ms | 2.08 ms | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-variant-min-pk"></a>wall-online-p90 | 2.09 ms | 2.08 ms | 2.13 ms | p90 | 350 |

<a id="t17-n25-f16-variant-min-sig"></a>

## t = 17, n = 25, f = 16, variant = min-sig

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t17-n25-f16-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t17-n25-f16-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t17-n25-f16-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t17-n25-f16-variant-min-sig"></a>coordinator-bytes-later | 544 B | 544 B | 544 B | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-variant-min-sig"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-variant-min-sig"></a>cpu-coordinator | 1.25 ms | 1.25 ms | 1.25 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-variant-min-sig"></a>cpu-coordinator-keygen | 13.1 ms | 13.1 ms | 13.2 ms | median | 7 |
| <a id="cpu-coordinator-online-t17-n25-f16-variant-min-sig"></a>cpu-coordinator-online | 1.25 ms | 1.25 ms | 1.25 ms | median | 350 |
| <a id="cpu-party-t17-n25-f16-variant-min-sig"></a>cpu-party | 170 µs | 169 µs | 171 µs | median | 350 |
| <a id="cpu-party-keygen-t17-n25-f16-variant-min-sig"></a>cpu-party-keygen | 551 µs | 546 µs | 555 µs | median | 7 |
| <a id="cpu-party-mean-t17-n25-f16-variant-min-sig"></a>cpu-party-mean | 160 µs | 160 µs | 160 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-variant-min-sig"></a>cpu-party-mean-keygen | 527 µs | 527 µs | 528 µs | median | 7 |
| <a id="cpu-party-mean-online-t17-n25-f16-variant-min-sig"></a>cpu-party-mean-online | 160 µs | 160 µs | 160 µs | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-variant-min-sig"></a>cpu-party-online | 170 µs | 169 µs | 171 µs | median | 350 |
| <a id="in-bytes-keygen-t17-n25-f16-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t17-n25-f16-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t17-n25-f16-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t17-n25-f16-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-variant-min-sig"></a>verify-bytes | 52 B | 52 B | 52 B | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-variant-min-sig"></a>verify-bytes-first | 3.65 kB | 3.65 kB | 3.65 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-variant-min-sig"></a>verify-time | 1.58 ms | 1.58 ms | 1.58 ms | median | 124 |
| <a id="verify-time-first-t17-n25-f16-variant-min-sig"></a>verify-time-first | 14 ms | 14 ms | 14 ms | median | 31 |
| <a id="wall-t17-n25-f16-variant-min-sig"></a>wall | 1.43 ms | 1.42 ms | 1.43 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-variant-min-sig"></a>wall-first | 1.43 ms | 1.42 ms | 1.44 ms | median | 7 |
| <a id="wall-keygen-t17-n25-f16-variant-min-sig"></a>wall-keygen | 13.7 ms | 13.7 ms | 13.7 ms | median | 7 |
| <a id="wall-online-t17-n25-f16-variant-min-sig"></a>wall-online | 1.43 ms | 1.42 ms | 1.43 ms | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-variant-min-sig"></a>wall-online-p90 | 1.44 ms | 1.42 ms | 1.46 ms | p90 | 350 |

<a id="t17-n25-f8-group-costs"></a>

## t = 17, n = 25, f = 8, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t17-n25-f8-group-costs"></a>cost-assemble | 14.4 µs | 14.4 µs | 14.4 µs | median | 1 |
| <a id="cost-check-t17-n25-f8-group-costs"></a>cost-check | 954 µs | 954 µs | 954 µs | median | 1 |
| <a id="cost-form-t17-n25-f8-group-costs"></a>cost-form | 909 µs | 909 µs | 909 µs | median | 1 |
| <a id="cost-form-vote-t17-n25-f8-group-costs"></a>cost-form-vote | 64.4 µs | 64.4 µs | 64.4 µs | median | 1 |
| <a id="cost-hash-t17-n25-f8-group-costs"></a>cost-hash | 652 µs | 652 µs | 652 µs | median | 1 |
| <a id="cost-later-check-t17-n25-f8-group-costs"></a>cost-later-check | 955 µs | 955 µs | 955 µs | median | 1 |
| <a id="cost-later-form-t17-n25-f8-group-costs"></a>cost-later-form | 911 µs | 911 µs | 911 µs | median | 1 |
| <a id="cost-later-form-vote-t17-n25-f8-group-costs"></a>cost-later-form-vote | 64.1 µs | 64.1 µs | 64.1 µs | median | 1 |
| <a id="cost-sign-t17-n25-f8-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t17-n25-f8-group-costs"></a>cost-single | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-vote-t17-n25-f8-group-costs"></a>cost-vote | 144 µs | 144 µs | 144 µs | median | 1 |
| <a id="cost-votes-t17-n25-f8-group-costs"></a>cost-votes | 1.02 ms | 1.02 ms | 1.02 ms | median | 1 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads1"></a>verify-time | 955 µs | 953 µs | 955 µs | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 2 ms | 2 ms | 2 ms | median | 124 |

<a id="t17-n25-f8-library-commonware-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-commonware-keys-cached-threads4"></a>verify-time | 955 µs | 954 µs | 956 µs | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.26 ms | 1.25 ms | 1.26 ms | median | 124 |

<a id="t17-n25-f8-library-commonware-keys-cached"></a>

## t = 17, n = 25, f = 8, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-commonware-keys-cached"></a>cpu-verify-vote | 921 µs | 920 µs | 922 µs | median | 248 |

<a id="t17-n25-f8-library-commonware"></a>

## t = 17, n = 25, f = 8, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-commonware"></a>cert-bytes | 60 B | 60 B | 60 B | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-commonware"></a>cpu-assemble | 13.3 µs | 13.3 µs | 13.3 µs | median | 15872 |
| <a id="cpu-sign-vote-t17-n25-f8-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t17-n25-f8-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.39 | 9.39 | 9.39 | median | 282 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.706 | 0.706 | 0.706 | median | 282 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 14.2 kB | 14.2 kB | 14.2 kB | median | 282 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 282 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.99 kB | 6.99 kB | 6.99 kB | median | 282 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.13 kB | 6.13 kB | 6.13 kB | median | 282 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.488 | 0.488 | 0.488 | median | 282 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 7.95 ms | 7.95 ms | 7.95 ms | median | 282 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.929 | 0.929 | 0.929 | median | 282 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.08 | 1.08 | 1.08 | median | 282 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 19.9 kB | 19.9 kB | 19.9 kB | median | 282 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 160 ms | 160 ms | 160 ms | median | 282 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 160 ms | 160 ms | 160 ms | median | 282 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.46 | 7.46 | 7.46 | median | 225 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.946 | 0.946 | 0.946 | median | 225 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 110 kB | 110 kB | 110 kB | median | 225 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 96.6 kB | 96.6 kB | 96.6 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.98 kB | 6.98 kB | 6.98 kB | median | 225 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.11 kB | 6.11 kB | 6.11 kB | median | 225 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.495 | 0.495 | 0.496 | median | 225 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 8.25 ms | 8.25 ms | 8.27 ms | median | 225 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.958 | 0.958 | 0.958 | median | 225 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 225 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 115 kB | 115 kB | 115 kB | median | 225 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 187 ms | 187 ms | 187 ms | median | 225 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 225 |

<a id="t25-n37-f12-group-costs"></a>

## t = 25, n = 37, f = 12, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t25-n37-f12-group-costs"></a>cost-assemble | 20.5 µs | 20.5 µs | 20.5 µs | median | 1 |
| <a id="cost-check-t25-n37-f12-group-costs"></a>cost-check | 967 µs | 967 µs | 967 µs | median | 1 |
| <a id="cost-form-t25-n37-f12-group-costs"></a>cost-form | 930 µs | 930 µs | 930 µs | median | 1 |
| <a id="cost-form-vote-t25-n37-f12-group-costs"></a>cost-form-vote | 64.3 µs | 64.3 µs | 64.3 µs | median | 1 |
| <a id="cost-hash-t25-n37-f12-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t25-n37-f12-group-costs"></a>cost-later-check | 972 µs | 972 µs | 972 µs | median | 1 |
| <a id="cost-later-form-t25-n37-f12-group-costs"></a>cost-later-form | 932 µs | 932 µs | 932 µs | median | 1 |
| <a id="cost-later-form-vote-t25-n37-f12-group-costs"></a>cost-later-form-vote | 64 µs | 64 µs | 64 µs | median | 1 |
| <a id="cost-sign-t25-n37-f12-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t25-n37-f12-group-costs"></a>cost-single | 925 µs | 925 µs | 925 µs | median | 1 |
| <a id="cost-vote-t25-n37-f12-group-costs"></a>cost-vote | 142 µs | 142 µs | 142 µs | median | 1 |
| <a id="cost-votes-t25-n37-f12-group-costs"></a>cost-votes | 1.02 ms | 1.02 ms | 1.02 ms | median | 1 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads1"></a>verify-time | 971 µs | 970 µs | 972 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 2.54 ms | 2.53 ms | 2.54 ms | median | 62 |

<a id="t25-n37-f12-library-commonware-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-commonware-keys-cached-threads4"></a>verify-time | 970 µs | 970 µs | 971 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.41 ms | 1.41 ms | 1.42 ms | median | 124 |

<a id="t25-n37-f12-library-commonware-keys-cached"></a>

## t = 25, n = 37, f = 12, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-commonware-keys-cached"></a>cpu-verify-vote | 922 µs | 921 µs | 923 µs | median | 248 |

<a id="t25-n37-f12-library-commonware"></a>

## t = 25, n = 37, f = 12, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-commonware"></a>cert-bytes | 61 B | 61 B | 61 B | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-commonware"></a>cpu-assemble | 19.5 µs | 19.4 µs | 19.5 µs | median | 15872 |
| <a id="cpu-sign-vote-t25-n37-f12-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t25-n37-f12-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 7.33 | 7.33 | 7.33 | median | 441 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes | 0.706 | 0.706 | 0.707 | median | 441 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 19.2 kB | 19.2 kB | 19.2 kB | median | 441 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 441 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.75 kB | 9.75 kB | 9.75 kB | median | 441 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.37 kB | 8.37 kB | 8.37 kB | median | 441 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu | 0.502 | 0.502 | 0.503 | median | 441 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 10.3 ms | 10.3 ms | 10.3 ms | median | 441 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-latency | 0.956 | 0.95 | 0.956 | median | 441 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-rate | 1.05 | 1.03 | 1.06 | median | 441 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 26.9 kB | 26.9 kB | 26.9 kB | median | 441 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 212 ms | 212 ms | 212 ms | median | 441 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 264 ms | 264 ms | 264 ms | median | 441 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 7.34 | 7.34 | 7.34 | median | 441 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes | 0.707 | 0.707 | 0.707 | median | 441 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 19.2 kB | 19.2 kB | 19.2 kB | median | 441 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 441 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.74 kB | 9.74 kB | 9.75 kB | median | 441 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.37 kB | 8.37 kB | 8.37 kB | median | 441 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu | 0.503 | 0.503 | 0.503 | median | 441 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 10.3 ms | 10.3 ms | 10.3 ms | median | 441 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-latency | 0.957 | 0.95 | 0.957 | median | 441 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.02 | 1.05 | median | 441 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 26.9 kB | 26.9 kB | 26.9 kB | median | 441 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 212 ms | 212 ms | 212 ms | median | 441 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 264 ms | 264 ms | 264 ms | median | 441 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 5.67 | 5.67 | 5.68 | median | 342 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes | 0.932 | 0.931 | 0.933 | median | 342 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 116 kB | 116 kB | 116 kB | median | 342 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 97.7 kB | 98.1 kB | median | 342 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.71 kB | 9.7 kB | 9.71 kB | median | 342 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.33 kB | 8.33 kB | 8.34 kB | median | 342 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu | 0.51 | 0.509 | 0.51 | median | 342 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 10.6 ms | 10.6 ms | 10.6 ms | median | 342 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-latency | 0.96 | 0.96 | 0.967 | median | 342 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.01 | 1.04 | median | 342 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 124 kB | 124 kB | 124 kB | median | 342 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 253 ms | 253 ms | 253 ms | median | 342 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 305 ms | 305 ms | 305 ms | median | 342 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 7.19 | 7.19 | 7.19 | median | 432 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes | 0.938 | 0.938 | 0.939 | median | 432 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 116 kB | 116 kB | 116 kB | median | 432 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.3 kB | 98.3 kB | 98.3 kB | median | 432 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.76 kB | 9.75 kB | 9.76 kB | median | 432 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 8.38 kB | 8.38 kB | 8.39 kB | median | 432 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu | 0.51 | 0.51 | 0.511 | median | 432 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 10.5 ms | 10.5 ms | 10.5 ms | median | 432 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-latency | 0.96 | 0.953 | 0.96 | median | 432 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.02 | 1.05 | median | 432 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 124 kB | 124 kB | 124 kB | median | 432 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 216 ms | 216 ms | 216 ms | median | 432 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 267 ms | 267 ms | 267 ms | median | 432 |

<a id="t34-n50-f16-group-costs"></a>

## t = 34, n = 50, f = 16, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t34-n50-f16-group-costs"></a>cost-assemble | 27.7 µs | 27.7 µs | 27.7 µs | median | 1 |
| <a id="cost-check-t34-n50-f16-group-costs"></a>cost-check | 985 µs | 985 µs | 985 µs | median | 1 |
| <a id="cost-form-t34-n50-f16-group-costs"></a>cost-form | 954 µs | 954 µs | 954 µs | median | 1 |
| <a id="cost-form-vote-t34-n50-f16-group-costs"></a>cost-form-vote | 64.2 µs | 64.2 µs | 64.2 µs | median | 1 |
| <a id="cost-hash-t34-n50-f16-group-costs"></a>cost-hash | 652 µs | 652 µs | 652 µs | median | 1 |
| <a id="cost-later-check-t34-n50-f16-group-costs"></a>cost-later-check | 989 µs | 989 µs | 989 µs | median | 1 |
| <a id="cost-later-form-t34-n50-f16-group-costs"></a>cost-later-form | 959 µs | 959 µs | 959 µs | median | 1 |
| <a id="cost-later-form-vote-t34-n50-f16-group-costs"></a>cost-later-form-vote | 63.8 µs | 63.8 µs | 63.8 µs | median | 1 |
| <a id="cost-sign-t34-n50-f16-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t34-n50-f16-group-costs"></a>cost-single | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-vote-t34-n50-f16-group-costs"></a>cost-vote | 132 µs | 132 µs | 132 µs | median | 1 |
| <a id="cost-votes-t34-n50-f16-group-costs"></a>cost-votes | 1.03 ms | 1.03 ms | 1.03 ms | median | 1 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.15 | 9.15 | 9.15 | median | 276 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.71 | 0.71 | 0.71 | median | 276 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 24.5 kB | 24.5 kB | 24.5 kB | median | 276 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 276 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 12.7 kB | 12.6 kB | 12.7 kB | median | 276 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 10.8 kB | 10.8 kB | 10.8 kB | median | 276 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.495 | 0.495 | 0.495 | median | 276 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.1 ms | 12.1 ms | 12.1 ms | median | 276 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.901 | 0.901 | 0.901 | median | 276 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.11 | 1.11 | 1.11 | median | 276 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 34.5 kB | 34.5 kB | 34.5 kB | median | 276 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 164 ms | 164 ms | 164 ms | median | 276 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 164 ms | 164 ms | 164 ms | median | 276 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.32 | 6.32 | 6.32 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.931 | 0.931 | 0.931 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 123 kB | 123 kB | 123 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 99.7 kB | 99.7 kB | 99.7 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 12.7 kB | 12.7 kB | 12.7 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 10.8 kB | 10.8 kB | 10.8 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.505 | 0.504 | 0.505 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.6 ms | 12.6 ms | 12.6 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.946 | 0.946 | 0.946 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 133 kB | 133 kB | 133 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 212 ms | 212 ms | 212 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 213 ms | 213 ms | 213 ms | median | 189 |

<a id="t43-n64-f21-group-costs"></a>

## t = 43, n = 64, f = 21, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t43-n64-f21-group-costs"></a>cost-assemble | 34.3 µs | 34.3 µs | 34.3 µs | median | 1 |
| <a id="cost-check-t43-n64-f21-group-costs"></a>cost-check | 1 ms | 1 ms | 1 ms | median | 1 |
| <a id="cost-form-t43-n64-f21-group-costs"></a>cost-form | 975 µs | 975 µs | 975 µs | median | 1 |
| <a id="cost-form-vote-t43-n64-f21-group-costs"></a>cost-form-vote | 64.4 µs | 64.4 µs | 64.4 µs | median | 1 |
| <a id="cost-hash-t43-n64-f21-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t43-n64-f21-group-costs"></a>cost-later-check | 1 ms | 1 ms | 1 ms | median | 1 |
| <a id="cost-later-form-t43-n64-f21-group-costs"></a>cost-later-form | 976 µs | 976 µs | 976 µs | median | 1 |
| <a id="cost-later-form-vote-t43-n64-f21-group-costs"></a>cost-later-form-vote | 64.1 µs | 64.1 µs | 64.1 µs | median | 1 |
| <a id="cost-sign-t43-n64-f21-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t43-n64-f21-group-costs"></a>cost-single | 923 µs | 923 µs | 923 µs | median | 1 |
| <a id="cost-vote-t43-n64-f21-group-costs"></a>cost-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-votes-t43-n64-f21-group-costs"></a>cost-votes | 1.03 ms | 1.03 ms | 1.03 ms | median | 1 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads1"></a>verify-time | 1.01 ms | 1 ms | 1.01 ms | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 3.74 ms | 3.74 ms | 3.74 ms | median | 62 |

<a id="t43-n64-f21-library-commonware-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-commonware-keys-cached-threads4"></a>verify-time | 1.01 ms | 1 ms | 1.01 ms | median | 248 |
| <a id="wall-form-notarization-t43-n64-f21-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 1.72 ms | 1.71 ms | 1.72 ms | median | 62 |

<a id="t43-n64-f21-library-commonware-keys-cached"></a>

## t = 43, n = 64, f = 21, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-commonware-keys-cached"></a>cpu-verify-vote | 923 µs | 922 µs | 924 µs | median | 248 |

<a id="t43-n64-f21-library-commonware"></a>

## t = 43, n = 64, f = 21, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-commonware"></a>cert-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-commonware"></a>cpu-assemble | 33.3 µs | 33.3 µs | 33.3 µs | median | 7936 |
| <a id="cpu-sign-vote-t43-n64-f21-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t43-n64-f21-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.87 | 8.87 | 8.87 | median | 264 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.725 | 0.725 | 0.725 | median | 264 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 38.7 kB | 38.7 kB | 38.7 kB | median | 264 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 264 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 20.8 kB | 20.8 kB | 20.8 kB | median | 264 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 264 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.498 | 0.498 | 0.498 | median | 264 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 17.6 ms | 17.6 ms | 17.6 ms | median | 264 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.867 | 0.866 | 0.867 | median | 264 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.15 | 1.15 | 1.15 | median | 264 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 54.2 kB | 54.2 kB | 54.2 kB | median | 264 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 169 ms | 169 ms | 169 ms | median | 264 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 169 ms | 169 ms | 169 ms | median | 264 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 5.26 | 5.26 | 5.26 | median | 159 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes | 0.912 | 0.912 | 0.912 | median | 159 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 138 kB | 138 kB | 138 kB | median | 159 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 99.9 kB | 99.9 kB | 99.9 kB | median | 159 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 21 kB | 21 kB | 21 kB | median | 159 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 159 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu | 0.509 | 0.509 | 0.51 | median | 159 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 18.3 ms | 18.3 ms | 18.3 ms | median | 159 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-latency | 0.934 | 0.934 | 0.934 | median | 159 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-rate | 1.05 | 1.05 | 1.05 | median | 159 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 153 kB | 153 kB | 153 kB | median | 159 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 246 ms | 246 ms | 246 ms | median | 159 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 247 ms | 247 ms | 247 ms | median | 159 |

<a id="t67-n100-f33-group-costs"></a>

## t = 67, n = 100, f = 33, group = costs

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t67-n100-f33-group-costs"></a>cost-assemble | 53.2 µs | 53.2 µs | 53.2 µs | median | 1 |
| <a id="cost-check-t67-n100-f33-group-costs"></a>cost-check | 1.05 ms | 1.05 ms | 1.05 ms | median | 1 |
| <a id="cost-form-t67-n100-f33-group-costs"></a>cost-form | 1.04 ms | 1.04 ms | 1.04 ms | median | 1 |
| <a id="cost-form-vote-t67-n100-f33-group-costs"></a>cost-form-vote | 64.3 µs | 64.3 µs | 64.3 µs | median | 1 |
| <a id="cost-hash-t67-n100-f33-group-costs"></a>cost-hash | 652 µs | 652 µs | 652 µs | median | 1 |
| <a id="cost-later-check-t67-n100-f33-group-costs"></a>cost-later-check | 1.05 ms | 1.05 ms | 1.05 ms | median | 1 |
| <a id="cost-later-form-t67-n100-f33-group-costs"></a>cost-later-form | 1.04 ms | 1.04 ms | 1.04 ms | median | 1 |
| <a id="cost-later-form-vote-t67-n100-f33-group-costs"></a>cost-later-form-vote | 64.1 µs | 64.1 µs | 64.1 µs | median | 1 |
| <a id="cost-sign-t67-n100-f33-group-costs"></a>cost-sign | 153 µs | 153 µs | 153 µs | median | 1 |
| <a id="cost-single-t67-n100-f33-group-costs"></a>cost-single | 922 µs | 922 µs | 922 µs | median | 1 |
| <a id="cost-vote-t67-n100-f33-group-costs"></a>cost-vote | 120 µs | 120 µs | 120 µs | median | 1 |
| <a id="cost-votes-t67-n100-f33-group-costs"></a>cost-votes | 1.05 ms | 1.05 ms | 1.05 ms | median | 1 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 1

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads1"></a>verify-time | 1.05 ms | 1.05 ms | 1.05 ms | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads1"></a>wall-form-notarization | 5.35 ms | 5.34 ms | 5.36 ms | median | 31 |

<a id="t67-n100-f33-library-commonware-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached, threads = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-commonware-keys-cached-threads4"></a>verify-time | 1.05 ms | 1.05 ms | 1.05 ms | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-commonware-keys-cached-threads4"></a>wall-form-notarization | 2.17 ms | 2.17 ms | 2.17 ms | median | 62 |

<a id="t67-n100-f33-library-commonware-keys-cached"></a>

## t = 67, n = 100, f = 33, library = commonware, keys = cached

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-commonware-keys-cached"></a>cpu-verify-vote | 923 µs | 922 µs | 925 µs | median | 248 |

<a id="t67-n100-f33-library-commonware"></a>

## t = 67, n = 100, f = 33, library = commonware

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-commonware"></a>cert-bytes | 69 B | 69 B | 69 B | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-commonware"></a>cpu-assemble | 52 µs | 52 µs | 52.1 µs | median | 3968 |
| <a id="cpu-sign-vote-t67-n100-f33-library-commonware"></a>cpu-sign-vote | 155 µs | 155 µs | 155 µs | median | 1984 |
| <a id="vote-bytes-t67-n100-f33-library-commonware"></a>vote-bytes | 48 B | 48 B | 48 B | mean | 1 |

<a id="t67-n100-f66-variant-min-pk-keys-cached-messages-each"></a>

## t = 67, n = 100, f = 66, variant = min-pk, keys = cached, messages = each

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-variant-min-pk-keys-cached-messages-each"></a>verify-time | 26 ms | 26 ms | 26.1 ms | median | 31 |

<a id="t67-n100-f66-variant-min-sig-keys-cached-messages-each"></a>

## t = 67, n = 100, f = 66, variant = min-sig, keys = cached, messages = each

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-variant-min-sig-keys-cached-messages-each"></a>verify-time | 17.2 ms | 17.2 ms | 17.3 ms | median | 31 |

<a id="t67-n100-f66-variant-min-pk-keys-cached"></a>

## t = 67, n = 100, f = 66, variant = min-pk, keys = cached

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-variant-min-pk-keys-cached"></a>verify-time | 1.13 ms | 1.13 ms | 1.13 ms | median | 248 |

<a id="t67-n100-f66-variant-min-sig-keys-cached"></a>

## t = 67, n = 100, f = 66, variant = min-sig, keys = cached

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-variant-min-sig-keys-cached"></a>verify-time | 1.05 ms | 1.05 ms | 1.05 ms | median | 248 |

<a id="t67-n100-f66-variant-min-pk-messages-each"></a>

## t = 67, n = 100, f = 66, variant = min-pk, messages = each

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-pk-messages-each"></a>cpu-coordinator | 28.4 ms | 28.4 ms | 28.4 ms | median | 50 |
| <a id="verify-bytes-t67-n100-f66-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-pk-messages-each"></a>verify-time | 30.3 ms | 30.3 ms | 30.4 ms | median | 31 |

<a id="t67-n100-f66-variant-min-sig-messages-each"></a>

## t = 67, n = 100, f = 66, variant = min-sig, messages = each

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-sig-messages-each"></a>cpu-coordinator | 18.4 ms | 18.4 ms | 18.4 ms | median | 50 |
| <a id="verify-bytes-t67-n100-f66-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-sig-messages-each"></a>verify-time | 23.1 ms | 23.1 ms | 23.1 ms | median | 31 |

<a id="t67-n100-f66-variant-min-pk"></a>

## t = 67, n = 100, f = 66, variant = min-pk

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 7 |
| <a id="bytes-keygen-t67-n100-f66-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t67-n100-f66-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="bytes-online-t67-n100-f66-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f66-variant-min-pk"></a>coordinator-bytes-later | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-variant-min-pk"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-pk"></a>cpu-coordinator | 3.42 ms | 3.41 ms | 3.42 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-variant-min-pk"></a>cpu-coordinator-keygen | 65.1 ms | 65 ms | 65.2 ms | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f66-variant-min-pk"></a>cpu-coordinator-online | 3.42 ms | 3.41 ms | 3.42 ms | median | 350 |
| <a id="cpu-party-t67-n100-f66-variant-min-pk"></a>cpu-party | 393 µs | 393 µs | 393 µs | median | 350 |
| <a id="cpu-party-keygen-t67-n100-f66-variant-min-pk"></a>cpu-party-keygen | 602 µs | 598 µs | 604 µs | median | 7 |
| <a id="cpu-party-mean-t67-n100-f66-variant-min-pk"></a>cpu-party-mean | 379 µs | 379 µs | 379 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-variant-min-pk"></a>cpu-party-mean-keygen | 569 µs | 569 µs | 570 µs | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f66-variant-min-pk"></a>cpu-party-mean-online | 379 µs | 379 µs | 379 µs | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-variant-min-pk"></a>cpu-party-online | 393 µs | 393 µs | 393 µs | median | 350 |
| <a id="in-bytes-keygen-t67-n100-f66-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t67-n100-f66-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t67-n100-f66-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t67-n100-f66-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-variant-min-pk"></a>verify-bytes | 109 B | 109 B | 109 B | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-variant-min-pk"></a>verify-bytes-first | 14.5 kB | 14.5 kB | 14.5 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-pk"></a>verify-time | 2.24 ms | 2.24 ms | 2.24 ms | median | 124 |
| <a id="verify-time-first-t67-n100-f66-variant-min-pk"></a>verify-time-first | 66.1 ms | 66 ms | 66.2 ms | median | 31 |
| <a id="wall-t67-n100-f66-variant-min-pk"></a>wall | 3.82 ms | 3.81 ms | 3.82 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-variant-min-pk"></a>wall-first | 3.82 ms | 3.82 ms | 3.82 ms | median | 7 |
| <a id="wall-keygen-t67-n100-f66-variant-min-pk"></a>wall-keygen | 65.7 ms | 65.6 ms | 65.8 ms | median | 7 |
| <a id="wall-online-t67-n100-f66-variant-min-pk"></a>wall-online | 3.82 ms | 3.81 ms | 3.82 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-variant-min-pk"></a>wall-online-p90 | 3.84 ms | 3.81 ms | 4.7 ms | p90 | 350 |

<a id="t67-n100-f66-variant-min-sig"></a>

## t = 67, n = 100, f = 66, variant = min-sig

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 7 |
| <a id="bytes-keygen-t67-n100-f66-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 7 |
| <a id="bytes-later-t67-n100-f66-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 350 |
| <a id="bytes-online-t67-n100-f66-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 350 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f66-variant-min-sig"></a>coordinator-bytes-later | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-variant-min-sig"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-variant-min-sig"></a>cpu-coordinator | 2.18 ms | 2.18 ms | 2.18 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-variant-min-sig"></a>cpu-coordinator-keygen | 49.5 ms | 49.5 ms | 49.6 ms | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f66-variant-min-sig"></a>cpu-coordinator-online | 2.18 ms | 2.18 ms | 2.18 ms | median | 350 |
| <a id="cpu-party-t67-n100-f66-variant-min-sig"></a>cpu-party | 173 µs | 172 µs | 174 µs | median | 350 |
| <a id="cpu-party-keygen-t67-n100-f66-variant-min-sig"></a>cpu-party-keygen | 565 µs | 565 µs | 570 µs | median | 7 |
| <a id="cpu-party-mean-t67-n100-f66-variant-min-sig"></a>cpu-party-mean | 160 µs | 160 µs | 160 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-variant-min-sig"></a>cpu-party-mean-keygen | 526 µs | 525 µs | 526 µs | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f66-variant-min-sig"></a>cpu-party-mean-online | 160 µs | 160 µs | 160 µs | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-variant-min-sig"></a>cpu-party-online | 173 µs | 172 µs | 174 µs | median | 350 |
| <a id="in-bytes-keygen-t67-n100-f66-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t67-n100-f66-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t67-n100-f66-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t67-n100-f66-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-variant-min-sig"></a>verify-bytes | 61 B | 61 B | 61 B | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-variant-min-sig"></a>verify-bytes-first | 14.5 kB | 14.5 kB | 14.5 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-variant-min-sig"></a>verify-time | 3.25 ms | 3.25 ms | 3.26 ms | median | 62 |
| <a id="verify-time-first-t67-n100-f66-variant-min-sig"></a>verify-time-first | 50.4 ms | 50.3 ms | 50.4 ms | median | 31 |
| <a id="wall-t67-n100-f66-variant-min-sig"></a>wall | 2.36 ms | 2.36 ms | 2.36 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-variant-min-sig"></a>wall-first | 2.37 ms | 2.36 ms | 2.37 ms | median | 7 |
| <a id="wall-keygen-t67-n100-f66-variant-min-sig"></a>wall-keygen | 50.1 ms | 50 ms | 50.1 ms | median | 7 |
| <a id="wall-online-t67-n100-f66-variant-min-sig"></a>wall-online | 2.36 ms | 2.36 ms | 2.36 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-variant-min-sig"></a>wall-online-p90 | 2.38 ms | 2.36 ms | 2.44 ms | p90 | 350 |

<a id="t171-n256-f170-variant-min-pk-keys-cached-messages-each"></a>

## t = 171, n = 256, f = 170, variant = min-pk, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-variant-min-pk-keys-cached-messages-each"></a>verify-time | 65.3 ms | 65.2 ms | 65.3 ms | median | 31 |

<a id="t171-n256-f170-variant-min-sig-keys-cached-messages-each"></a>

## t = 171, n = 256, f = 170, variant = min-sig, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-variant-min-sig-keys-cached-messages-each"></a>verify-time | 42.9 ms | 42.8 ms | 42.9 ms | median | 31 |

<a id="t171-n256-f170-variant-min-pk-keys-cached"></a>

## t = 171, n = 256, f = 170, variant = min-pk, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-variant-min-pk-keys-cached"></a>verify-time | 1.21 ms | 1.21 ms | 1.21 ms | median | 248 |

<a id="t171-n256-f170-variant-min-sig-keys-cached"></a>

## t = 171, n = 256, f = 170, variant = min-sig, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-variant-min-sig-keys-cached"></a>verify-time | 1.25 ms | 1.25 ms | 1.25 ms | median | 124 |

<a id="t171-n256-f170-variant-min-pk-messages-each"></a>

## t = 171, n = 256, f = 170, variant = min-pk, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t171-n256-f170-variant-min-pk-messages-each"></a>cpu-coordinator | 71.1 ms | 71.1 ms | 71.1 ms | median | 50 |
| <a id="verify-bytes-t171-n256-f170-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t171-n256-f170-variant-min-pk-messages-each"></a>verify-time | 76.2 ms | 76.2 ms | 76.3 ms | median | 31 |

<a id="t171-n256-f170-variant-min-sig-messages-each"></a>

## t = 171, n = 256, f = 170, variant = min-sig, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t171-n256-f170-variant-min-sig-messages-each"></a>cpu-coordinator | 45.8 ms | 45.7 ms | 45.8 ms | median | 50 |
| <a id="verify-bytes-t171-n256-f170-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t171-n256-f170-variant-min-sig-messages-each"></a>verify-time | 57.9 ms | 57.8 ms | 57.9 ms | median | 31 |

<a id="t171-n256-f170-variant-min-pk"></a>

## t = 171, n = 256, f = 170, variant = min-pk

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t171-n256-f170-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 2 |
| <a id="bytes-keygen-t171-n256-f170-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t171-n256-f170-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 50 |
| <a id="bytes-online-t171-n256-f170-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t171-n256-f170-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t171-n256-f170-variant-min-pk"></a>coordinator-bytes-later | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="coordinator-bytes-online-t171-n256-f170-variant-min-pk"></a>coordinator-bytes-online | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="cpu-coordinator-t171-n256-f170-variant-min-pk"></a>cpu-coordinator | 7 ms | 7 ms | 7.01 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t171-n256-f170-variant-min-pk"></a>cpu-coordinator-keygen | 164 ms | 164 ms | 164 ms | median | 2 |
| <a id="cpu-coordinator-online-t171-n256-f170-variant-min-pk"></a>cpu-coordinator-online | 7 ms | 7 ms | 7.01 ms | median | 50 |
| <a id="cpu-party-mean-t171-n256-f170-variant-min-pk"></a>cpu-party-mean | 379 µs | 379 µs | 379 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t171-n256-f170-variant-min-pk"></a>cpu-party-mean-keygen | 570 µs | 570 µs | 571 µs | median | 2 |
| <a id="in-bytes-keygen-t171-n256-f170-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t171-n256-f170-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t171-n256-f170-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t171-n256-f170-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t171-n256-f170-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t171-n256-f170-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t171-n256-f170-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t171-n256-f170-variant-min-pk"></a>verify-bytes | 128 B | 128 B | 128 B | mean | 1 |
| <a id="verify-bytes-first-t171-n256-f170-variant-min-pk"></a>verify-bytes-first | 37 kB | 37 kB | 37 kB | mean | 1 |
| <a id="verify-time-t171-n256-f170-variant-min-pk"></a>verify-time | 3.95 ms | 3.95 ms | 3.96 ms | median | 62 |
| <a id="verify-time-first-t171-n256-f170-variant-min-pk"></a>verify-time-first | 166 ms | 165 ms | 166 ms | median | 3 |
| <a id="wall-t171-n256-f170-variant-min-pk"></a>wall | 7.41 ms | 7.41 ms | 7.42 ms | median | 50 |
| <a id="wall-first-t171-n256-f170-variant-min-pk"></a>wall-first | 7.42 ms | 7.42 ms | 7.42 ms | median | 2 |
| <a id="wall-keygen-t171-n256-f170-variant-min-pk"></a>wall-keygen | 165 ms | 165 ms | 165 ms | median | 2 |
| <a id="wall-online-t171-n256-f170-variant-min-pk"></a>wall-online | 7.41 ms | 7.41 ms | 7.42 ms | median | 50 |
| <a id="wall-online-p90-t171-n256-f170-variant-min-pk"></a>wall-online-p90 | 7.44 ms | 7.42 ms | 7.49 ms | p90 | 50 |

<a id="t171-n256-f170-variant-min-sig"></a>

## t = 171, n = 256, f = 170, variant = min-sig

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t171-n256-f170-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 2 |
| <a id="bytes-keygen-t171-n256-f170-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t171-n256-f170-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 50 |
| <a id="bytes-online-t171-n256-f170-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t171-n256-f170-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t171-n256-f170-variant-min-sig"></a>coordinator-bytes-later | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="coordinator-bytes-online-t171-n256-f170-variant-min-sig"></a>coordinator-bytes-online | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="cpu-coordinator-t171-n256-f170-variant-min-sig"></a>cpu-coordinator | 4.11 ms | 4.11 ms | 4.11 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t171-n256-f170-variant-min-sig"></a>cpu-coordinator-keygen | 125 ms | 125 ms | 125 ms | median | 2 |
| <a id="cpu-coordinator-online-t171-n256-f170-variant-min-sig"></a>cpu-coordinator-online | 4.11 ms | 4.11 ms | 4.11 ms | median | 50 |
| <a id="cpu-party-mean-t171-n256-f170-variant-min-sig"></a>cpu-party-mean | 160 µs | 160 µs | 160 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t171-n256-f170-variant-min-sig"></a>cpu-party-mean-keygen | 526 µs | 526 µs | 527 µs | median | 2 |
| <a id="in-bytes-keygen-t171-n256-f170-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t171-n256-f170-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t171-n256-f170-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t171-n256-f170-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t171-n256-f170-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t171-n256-f170-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t171-n256-f170-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t171-n256-f170-variant-min-sig"></a>verify-bytes | 80 B | 80 B | 80 B | mean | 1 |
| <a id="verify-bytes-first-t171-n256-f170-variant-min-sig"></a>verify-bytes-first | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-time-t171-n256-f170-variant-min-sig"></a>verify-time | 6.75 ms | 6.74 ms | 6.76 ms | median | 31 |
| <a id="verify-time-first-t171-n256-f170-variant-min-sig"></a>verify-time-first | 126 ms | 126 ms | 127 ms | median | 3 |
| <a id="wall-t171-n256-f170-variant-min-sig"></a>wall | 4.3 ms | 4.29 ms | 4.3 ms | median | 50 |
| <a id="wall-first-t171-n256-f170-variant-min-sig"></a>wall-first | 4.31 ms | 4.31 ms | 4.32 ms | median | 2 |
| <a id="wall-keygen-t171-n256-f170-variant-min-sig"></a>wall-keygen | 126 ms | 126 ms | 126 ms | median | 2 |
| <a id="wall-online-t171-n256-f170-variant-min-sig"></a>wall-online | 4.3 ms | 4.29 ms | 4.3 ms | median | 50 |
| <a id="wall-online-p90-t171-n256-f170-variant-min-sig"></a>wall-online-p90 | 4.31 ms | 4.29 ms | 4.42 ms | p90 | 50 |

<a id="t683-n1024-f682-variant-min-pk-keys-cached-messages-each"></a>

## t = 683, n = 1024, f = 682, variant = min-pk, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-variant-min-pk-keys-cached-messages-each"></a>verify-time | 258 ms | 258 ms | 259 ms | median | 31 |

<a id="t683-n1024-f682-variant-min-sig-keys-cached-messages-each"></a>

## t = 683, n = 1024, f = 682, variant = min-sig, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-variant-min-sig-keys-cached-messages-each"></a>verify-time | 169 ms | 169 ms | 169 ms | median | 31 |

<a id="t683-n1024-f682-variant-min-pk-keys-cached"></a>

## t = 683, n = 1024, f = 682, variant = min-pk, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-variant-min-pk-keys-cached"></a>verify-time | 1.58 ms | 1.58 ms | 1.59 ms | median | 124 |

<a id="t683-n1024-f682-variant-min-sig-keys-cached"></a>

## t = 683, n = 1024, f = 682, variant = min-sig, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-variant-min-sig-keys-cached"></a>verify-time | 2.23 ms | 2.23 ms | 2.23 ms | median | 124 |

<a id="t683-n1024-f682-variant-min-pk-messages-each"></a>

## t = 683, n = 1024, f = 682, variant = min-pk, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t683-n1024-f682-variant-min-pk-messages-each"></a>cpu-coordinator | 282 ms | 282 ms | 282 ms | median | 50 |
| <a id="verify-bytes-t683-n1024-f682-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t683-n1024-f682-variant-min-pk-messages-each"></a>verify-time | 302 ms | 302 ms | 302 ms | median | 31 |

<a id="t683-n1024-f682-variant-min-sig-messages-each"></a>

## t = 683, n = 1024, f = 682, variant = min-sig, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t683-n1024-f682-variant-min-sig-messages-each"></a>cpu-coordinator | 180 ms | 180 ms | 180 ms | median | 50 |
| <a id="verify-bytes-t683-n1024-f682-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t683-n1024-f682-variant-min-sig-messages-each"></a>verify-time | 229 ms | 229 ms | 229 ms | median | 31 |

<a id="t683-n1024-f682-variant-min-pk"></a>

## t = 683, n = 1024, f = 682, variant = min-pk

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t683-n1024-f682-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 2 |
| <a id="bytes-keygen-t683-n1024-f682-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t683-n1024-f682-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 50 |
| <a id="bytes-online-t683-n1024-f682-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t683-n1024-f682-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t683-n1024-f682-variant-min-pk"></a>coordinator-bytes-later | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="coordinator-bytes-online-t683-n1024-f682-variant-min-pk"></a>coordinator-bytes-online | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="cpu-coordinator-t683-n1024-f682-variant-min-pk"></a>cpu-coordinator | 24.5 ms | 24.5 ms | 24.5 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t683-n1024-f682-variant-min-pk"></a>cpu-coordinator-keygen | 646 ms | 646 ms | 646 ms | median | 2 |
| <a id="cpu-coordinator-online-t683-n1024-f682-variant-min-pk"></a>cpu-coordinator-online | 24.5 ms | 24.5 ms | 24.5 ms | median | 50 |
| <a id="cpu-party-mean-t683-n1024-f682-variant-min-pk"></a>cpu-party-mean | 378 µs | 378 µs | 378 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t683-n1024-f682-variant-min-pk"></a>cpu-party-mean-keygen | 569 µs | 569 µs | 569 µs | median | 2 |
| <a id="in-bytes-keygen-t683-n1024-f682-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t683-n1024-f682-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t683-n1024-f682-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t683-n1024-f682-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t683-n1024-f682-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t683-n1024-f682-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t683-n1024-f682-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t683-n1024-f682-variant-min-pk"></a>verify-bytes | 224 B | 224 B | 224 B | mean | 1 |
| <a id="verify-bytes-first-t683-n1024-f682-variant-min-pk"></a>verify-bytes-first | 148 kB | 148 kB | 148 kB | mean | 1 |
| <a id="verify-time-t683-n1024-f682-variant-min-pk"></a>verify-time | 12.3 ms | 12.3 ms | 12.4 ms | median | 31 |
| <a id="verify-time-first-t683-n1024-f682-variant-min-pk"></a>verify-time-first | 648 ms | 648 ms | 648 ms | median | 3 |
| <a id="wall-t683-n1024-f682-variant-min-pk"></a>wall | 25 ms | 25 ms | 25 ms | median | 50 |
| <a id="wall-first-t683-n1024-f682-variant-min-pk"></a>wall-first | 24.9 ms | 24.9 ms | 25 ms | median | 2 |
| <a id="wall-keygen-t683-n1024-f682-variant-min-pk"></a>wall-keygen | 646 ms | 646 ms | 646 ms | median | 2 |
| <a id="wall-online-t683-n1024-f682-variant-min-pk"></a>wall-online | 25 ms | 25 ms | 25 ms | median | 50 |
| <a id="wall-online-p90-t683-n1024-f682-variant-min-pk"></a>wall-online-p90 | 25 ms | 25 ms | 25 ms | p90 | 50 |

<a id="t683-n1024-f682-variant-min-sig"></a>

## t = 683, n = 1024, f = 682, variant = min-sig

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t683-n1024-f682-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 2 |
| <a id="bytes-keygen-t683-n1024-f682-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t683-n1024-f682-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 50 |
| <a id="bytes-online-t683-n1024-f682-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t683-n1024-f682-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t683-n1024-f682-variant-min-sig"></a>coordinator-bytes-later | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="coordinator-bytes-online-t683-n1024-f682-variant-min-sig"></a>coordinator-bytes-online | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="cpu-coordinator-t683-n1024-f682-variant-min-sig"></a>cpu-coordinator | 13.5 ms | 13.5 ms | 13.5 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t683-n1024-f682-variant-min-sig"></a>cpu-coordinator-keygen | 495 ms | 495 ms | 495 ms | median | 2 |
| <a id="cpu-coordinator-online-t683-n1024-f682-variant-min-sig"></a>cpu-coordinator-online | 13.5 ms | 13.5 ms | 13.5 ms | median | 50 |
| <a id="cpu-party-mean-t683-n1024-f682-variant-min-sig"></a>cpu-party-mean | 159 µs | 159 µs | 159 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t683-n1024-f682-variant-min-sig"></a>cpu-party-mean-keygen | 525 µs | 525 µs | 525 µs | median | 2 |
| <a id="in-bytes-keygen-t683-n1024-f682-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t683-n1024-f682-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t683-n1024-f682-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t683-n1024-f682-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t683-n1024-f682-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t683-n1024-f682-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t683-n1024-f682-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t683-n1024-f682-variant-min-sig"></a>verify-bytes | 176 B | 176 B | 176 B | mean | 1 |
| <a id="verify-bytes-first-t683-n1024-f682-variant-min-sig"></a>verify-bytes-first | 148 kB | 148 kB | 148 kB | mean | 1 |
| <a id="verify-time-t683-n1024-f682-variant-min-sig"></a>verify-time | 23.9 ms | 23.9 ms | 23.9 ms | median | 31 |
| <a id="verify-time-first-t683-n1024-f682-variant-min-sig"></a>verify-time-first | 498 ms | 498 ms | 498 ms | median | 3 |
| <a id="wall-t683-n1024-f682-variant-min-sig"></a>wall | 13.7 ms | 13.7 ms | 13.7 ms | median | 50 |
| <a id="wall-first-t683-n1024-f682-variant-min-sig"></a>wall-first | 13.7 ms | 13.7 ms | 13.7 ms | median | 2 |
| <a id="wall-keygen-t683-n1024-f682-variant-min-sig"></a>wall-keygen | 496 ms | 496 ms | 496 ms | median | 2 |
| <a id="wall-online-t683-n1024-f682-variant-min-sig"></a>wall-online | 13.7 ms | 13.7 ms | 13.7 ms | median | 50 |
| <a id="wall-online-p90-t683-n1024-f682-variant-min-sig"></a>wall-online-p90 | 13.7 ms | 13.7 ms | 13.7 ms | p90 | 50 |

<a id="t4032-n4032-f4031-variant-min-pk-keys-cached-messages-each"></a>

## t = 4032, n = 4032, f = 4031, variant = min-pk, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-variant-min-pk-keys-cached-messages-each"></a>verify-time | 1.52 s | 1.52 s | 1.52 s | median | 5 |

<a id="t4032-n4032-f4031-variant-min-sig-keys-cached-messages-each"></a>

## t = 4032, n = 4032, f = 4031, variant = min-sig, keys = cached, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-variant-min-sig-keys-cached-messages-each"></a>verify-time | 995 ms | 995 ms | 995 ms | median | 5 |

<a id="t4032-n4032-f4031-variant-min-pk-keys-cached"></a>

## t = 4032, n = 4032, f = 4031, variant = min-pk, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-variant-min-pk-keys-cached"></a>verify-time | 4.05 ms | 4.05 ms | 4.05 ms | median | 62 |

<a id="t4032-n4032-f4031-variant-min-sig-keys-cached"></a>

## t = 4032, n = 4032, f = 4031, variant = min-sig, keys = cached

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-variant-min-sig-keys-cached"></a>verify-time | 8.64 ms | 8.63 ms | 8.65 ms | median | 31 |

<a id="t4032-n4032-f4031-variant-min-pk-messages-each"></a>

## t = 4032, n = 4032, f = 4031, variant = min-pk, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t4032-n4032-f4031-variant-min-pk-messages-each"></a>cpu-coordinator | 1.66 s | 1.66 s | 1.66 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-variant-min-pk-messages-each"></a>verify-time | 1.78 s | 1.78 s | 1.78 s | median | 5 |

<a id="t4032-n4032-f4031-variant-min-sig-messages-each"></a>

## t = 4032, n = 4032, f = 4031, variant = min-sig, messages = each

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t4032-n4032-f4031-variant-min-sig-messages-each"></a>cpu-coordinator | 1.06 s | 1.06 s | 1.06 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-variant-min-sig-messages-each"></a>verify-time | 1.35 s | 1.35 s | 1.35 s | median | 5 |

<a id="t4032-n4032-f4031-variant-min-pk"></a>

## t = 4032, n = 4032, f = 4031, variant = min-pk

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4032-n4032-f4031-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 2 |
| <a id="bytes-keygen-t4032-n4032-f4031-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t4032-n4032-f4031-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 50 |
| <a id="bytes-online-t4032-n4032-f4031-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t4032-n4032-f4031-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t4032-n4032-f4031-variant-min-pk"></a>coordinator-bytes-later | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="coordinator-bytes-online-t4032-n4032-f4031-variant-min-pk"></a>coordinator-bytes-online | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="cpu-coordinator-t4032-n4032-f4031-variant-min-pk"></a>cpu-coordinator | 139 ms | 139 ms | 139 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t4032-n4032-f4031-variant-min-pk"></a>cpu-coordinator-keygen | 2.53 s | 2.53 s | 2.53 s | median | 2 |
| <a id="cpu-coordinator-online-t4032-n4032-f4031-variant-min-pk"></a>cpu-coordinator-online | 139 ms | 139 ms | 139 ms | median | 50 |
| <a id="cpu-party-mean-t4032-n4032-f4031-variant-min-pk"></a>cpu-party-mean | 378 µs | 378 µs | 378 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t4032-n4032-f4031-variant-min-pk"></a>cpu-party-mean-keygen | 569 µs | 569 µs | 569 µs | median | 2 |
| <a id="in-bytes-keygen-t4032-n4032-f4031-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t4032-n4032-f4031-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t4032-n4032-f4031-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t4032-n4032-f4031-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t4032-n4032-f4031-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t4032-n4032-f4031-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t4032-n4032-f4031-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t4032-n4032-f4031-variant-min-pk"></a>verify-bytes | 600 B | 600 B | 600 B | mean | 1 |
| <a id="verify-bytes-first-t4032-n4032-f4031-variant-min-pk"></a>verify-bytes-first | 581 kB | 581 kB | 581 kB | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-variant-min-pk"></a>verify-time | 67.1 ms | 67.1 ms | 67.2 ms | median | 31 |
| <a id="verify-time-first-t4032-n4032-f4031-variant-min-pk"></a>verify-time-first | 2.53 s | 2.53 s | 2.53 s | median | 3 |
| <a id="wall-t4032-n4032-f4031-variant-min-pk"></a>wall | 140 ms | 140 ms | 140 ms | median | 50 |
| <a id="wall-first-t4032-n4032-f4031-variant-min-pk"></a>wall-first | 140 ms | 140 ms | 140 ms | median | 2 |
| <a id="wall-keygen-t4032-n4032-f4031-variant-min-pk"></a>wall-keygen | 2.53 s | 2.53 s | 2.53 s | median | 2 |
| <a id="wall-online-t4032-n4032-f4031-variant-min-pk"></a>wall-online | 140 ms | 140 ms | 140 ms | median | 50 |
| <a id="wall-online-p90-t4032-n4032-f4031-variant-min-pk"></a>wall-online-p90 | 140 ms | 140 ms | 140 ms | p90 | 50 |

<a id="t4032-n4032-f4031-variant-min-sig"></a>

## t = 4032, n = 4032, f = 4031, variant = min-sig

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4032-n4032-f4031-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 2 |
| <a id="bytes-keygen-t4032-n4032-f4031-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t4032-n4032-f4031-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 50 |
| <a id="bytes-online-t4032-n4032-f4031-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t4032-n4032-f4031-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t4032-n4032-f4031-variant-min-sig"></a>coordinator-bytes-later | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="coordinator-bytes-online-t4032-n4032-f4031-variant-min-sig"></a>coordinator-bytes-online | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="cpu-coordinator-t4032-n4032-f4031-variant-min-sig"></a>cpu-coordinator | 74.8 ms | 74.8 ms | 74.8 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t4032-n4032-f4031-variant-min-sig"></a>cpu-coordinator-keygen | 1.94 s | 1.94 s | 1.94 s | median | 2 |
| <a id="cpu-coordinator-online-t4032-n4032-f4031-variant-min-sig"></a>cpu-coordinator-online | 74.8 ms | 74.8 ms | 74.8 ms | median | 50 |
| <a id="cpu-party-mean-t4032-n4032-f4031-variant-min-sig"></a>cpu-party-mean | 159 µs | 159 µs | 159 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t4032-n4032-f4031-variant-min-sig"></a>cpu-party-mean-keygen | 525 µs | 525 µs | 525 µs | median | 2 |
| <a id="in-bytes-keygen-t4032-n4032-f4031-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t4032-n4032-f4031-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t4032-n4032-f4031-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t4032-n4032-f4031-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t4032-n4032-f4031-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t4032-n4032-f4031-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t4032-n4032-f4031-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t4032-n4032-f4031-variant-min-sig"></a>verify-bytes | 552 B | 552 B | 552 B | mean | 1 |
| <a id="verify-bytes-first-t4032-n4032-f4031-variant-min-sig"></a>verify-bytes-first | 581 kB | 581 kB | 581 kB | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-variant-min-sig"></a>verify-time | 136 ms | 136 ms | 136 ms | median | 31 |
| <a id="verify-time-first-t4032-n4032-f4031-variant-min-sig"></a>verify-time-first | 1.95 s | 1.95 s | 1.95 s | median | 3 |
| <a id="wall-t4032-n4032-f4031-variant-min-sig"></a>wall | 75 ms | 75 ms | 75 ms | median | 50 |
| <a id="wall-first-t4032-n4032-f4031-variant-min-sig"></a>wall-first | 75 ms | 75 ms | 75 ms | median | 2 |
| <a id="wall-keygen-t4032-n4032-f4031-variant-min-sig"></a>wall-keygen | 1.94 s | 1.94 s | 1.94 s | median | 2 |
| <a id="wall-online-t4032-n4032-f4031-variant-min-sig"></a>wall-online | 75 ms | 75 ms | 75 ms | median | 50 |
| <a id="wall-online-p90-t4032-n4032-f4031-variant-min-sig"></a>wall-online-p90 | 75 ms | 75 ms | 75.5 ms | p90 | 50 |

<a id="t10923-n16128-f10922-variant-min-pk-keys-cached-messages-each"></a>

## t = 10923, n = 16128, f = 10922, variant = min-pk, keys = cached, messages = each

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-variant-min-pk-keys-cached-messages-each"></a>verify-time | 4.11 s | 4.11 s | 4.11 s | median | 5 |

<a id="t10923-n16128-f10922-variant-min-sig-keys-cached-messages-each"></a>

## t = 10923, n = 16128, f = 10922, variant = min-sig, keys = cached, messages = each

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-variant-min-sig-keys-cached-messages-each"></a>verify-time | 2.69 s | 2.68 s | 2.69 s | median | 5 |

<a id="t10923-n16128-f10922-variant-min-pk-keys-cached"></a>

## t = 10923, n = 16128, f = 10922, variant = min-pk, keys = cached

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-variant-min-pk-keys-cached"></a>verify-time | 9.03 ms | 9.03 ms | 9.04 ms | median | 31 |

<a id="t10923-n16128-f10922-variant-min-sig-keys-cached"></a>

## t = 10923, n = 16128, f = 10922, variant = min-sig, keys = cached

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-variant-min-sig-keys-cached"></a>verify-time | 21.7 ms | 21.7 ms | 21.8 ms | median | 31 |

<a id="t10923-n16128-f10922-variant-min-pk-messages-each"></a>

## t = 10923, n = 16128, f = 10922, variant = min-pk, messages = each

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t10923-n16128-f10922-variant-min-pk-messages-each"></a>cpu-coordinator | 4.47 s | 4.47 s | 4.48 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-variant-min-pk-messages-each"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-variant-min-pk-messages-each"></a>verify-time | 4.81 s | 4.81 s | 4.81 s | median | 5 |

<a id="t10923-n16128-f10922-variant-min-sig-messages-each"></a>

## t = 10923, n = 16128, f = 10922, variant = min-sig, messages = each

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-coordinator-t10923-n16128-f10922-variant-min-sig-messages-each"></a>cpu-coordinator | 2.86 s | 2.86 s | 2.86 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-variant-min-sig-messages-each"></a>verify-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-variant-min-sig-messages-each"></a>verify-time | 3.64 s | 3.64 s | 3.64 s | median | 5 |

<a id="t10923-n16128-f10922-variant-min-pk"></a>

## t = 10923, n = 16128, f = 10922, variant = min-pk

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t10923-n16128-f10922-variant-min-pk"></a>bytes-first | 96 B | 96 B | 96 B | mean | 2 |
| <a id="bytes-keygen-t10923-n16128-f10922-variant-min-pk"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t10923-n16128-f10922-variant-min-pk"></a>bytes-later | 96 B | 96 B | 96 B | mean | 50 |
| <a id="bytes-online-t10923-n16128-f10922-variant-min-pk"></a>bytes-online | 96 B | 96 B | 96 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t10923-n16128-f10922-variant-min-pk"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t10923-n16128-f10922-variant-min-pk"></a>coordinator-bytes-later | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="coordinator-bytes-online-t10923-n16128-f10922-variant-min-pk"></a>coordinator-bytes-online | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="cpu-coordinator-t10923-n16128-f10922-variant-min-pk"></a>cpu-coordinator | 374 ms | 374 ms | 374 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t10923-n16128-f10922-variant-min-pk"></a>cpu-coordinator-keygen | 10 s | 10 s | 10 s | median | 2 |
| <a id="cpu-coordinator-online-t10923-n16128-f10922-variant-min-pk"></a>cpu-coordinator-online | 374 ms | 374 ms | 374 ms | median | 50 |
| <a id="cpu-party-mean-t10923-n16128-f10922-variant-min-pk"></a>cpu-party-mean | 377 µs | 376 µs | 377 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t10923-n16128-f10922-variant-min-pk"></a>cpu-party-mean-keygen | 567 µs | 567 µs | 567 µs | median | 2 |
| <a id="in-bytes-keygen-t10923-n16128-f10922-variant-min-pk"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t10923-n16128-f10922-variant-min-pk"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t10923-n16128-f10922-variant-min-pk"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t10923-n16128-f10922-variant-min-pk"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t10923-n16128-f10922-variant-min-pk"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t10923-n16128-f10922-variant-min-pk"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t10923-n16128-f10922-variant-min-pk"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t10923-n16128-f10922-variant-min-pk"></a>verify-bytes | 2.11 kB | 2.11 kB | 2.11 kB | mean | 1 |
| <a id="verify-bytes-first-t10923-n16128-f10922-variant-min-pk"></a>verify-bytes-first | 2.32 MB | 2.32 MB | 2.32 MB | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-variant-min-pk"></a>verify-time | 179 ms | 179 ms | 180 ms | median | 31 |
| <a id="verify-time-first-t10923-n16128-f10922-variant-min-pk"></a>verify-time-first | 10 s | 10 s | 10 s | median | 3 |
| <a id="wall-t10923-n16128-f10922-variant-min-pk"></a>wall | 375 ms | 375 ms | 375 ms | median | 50 |
| <a id="wall-first-t10923-n16128-f10922-variant-min-pk"></a>wall-first | 375 ms | 375 ms | 375 ms | median | 2 |
| <a id="wall-keygen-t10923-n16128-f10922-variant-min-pk"></a>wall-keygen | 10 s | 10 s | 10 s | median | 2 |
| <a id="wall-online-t10923-n16128-f10922-variant-min-pk"></a>wall-online | 375 ms | 375 ms | 375 ms | median | 50 |
| <a id="wall-online-p90-t10923-n16128-f10922-variant-min-pk"></a>wall-online-p90 | 375 ms | 375 ms | 378 ms | p90 | 50 |

<a id="t10923-n16128-f10922-variant-min-sig"></a>

## t = 10923, n = 16128, f = 10922, variant = min-sig

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t10923-n16128-f10922-variant-min-sig"></a>bytes-first | 48 B | 48 B | 48 B | mean | 2 |
| <a id="bytes-keygen-t10923-n16128-f10922-variant-min-sig"></a>bytes-keygen | 144 B | 144 B | 144 B | mean | 2 |
| <a id="bytes-later-t10923-n16128-f10922-variant-min-sig"></a>bytes-later | 48 B | 48 B | 48 B | mean | 50 |
| <a id="bytes-online-t10923-n16128-f10922-variant-min-sig"></a>bytes-online | 48 B | 48 B | 48 B | mean | 50 |
| <a id="coordinator-bytes-keygen-t10923-n16128-f10922-variant-min-sig"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t10923-n16128-f10922-variant-min-sig"></a>coordinator-bytes-later | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="coordinator-bytes-online-t10923-n16128-f10922-variant-min-sig"></a>coordinator-bytes-online | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="cpu-coordinator-t10923-n16128-f10922-variant-min-sig"></a>cpu-coordinator | 200 ms | 200 ms | 200 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t10923-n16128-f10922-variant-min-sig"></a>cpu-coordinator-keygen | 7.73 s | 7.73 s | 7.73 s | median | 2 |
| <a id="cpu-coordinator-online-t10923-n16128-f10922-variant-min-sig"></a>cpu-coordinator-online | 200 ms | 200 ms | 200 ms | median | 50 |
| <a id="cpu-party-mean-t10923-n16128-f10922-variant-min-sig"></a>cpu-party-mean | 159 µs | 159 µs | 159 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t10923-n16128-f10922-variant-min-sig"></a>cpu-party-mean-keygen | 523 µs | 523 µs | 524 µs | median | 2 |
| <a id="in-bytes-keygen-t10923-n16128-f10922-variant-min-sig"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t10923-n16128-f10922-variant-min-sig"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t10923-n16128-f10922-variant-min-sig"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t10923-n16128-f10922-variant-min-sig"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t10923-n16128-f10922-variant-min-sig"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t10923-n16128-f10922-variant-min-sig"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t10923-n16128-f10922-variant-min-sig"></a>store | 32 B | 32 B | 32 B | mean | 2 |
| <a id="verify-bytes-t10923-n16128-f10922-variant-min-sig"></a>verify-bytes | 2.06 kB | 2.06 kB | 2.06 kB | mean | 1 |
| <a id="verify-bytes-first-t10923-n16128-f10922-variant-min-sig"></a>verify-bytes-first | 2.32 MB | 2.32 MB | 2.32 MB | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-variant-min-sig"></a>verify-time | 366 ms | 366 ms | 366 ms | median | 31 |
| <a id="verify-time-first-t10923-n16128-f10922-variant-min-sig"></a>verify-time-first | 7.76 s | 7.76 s | 7.76 s | median | 3 |
| <a id="wall-t10923-n16128-f10922-variant-min-sig"></a>wall | 201 ms | 201 ms | 201 ms | median | 50 |
| <a id="wall-first-t10923-n16128-f10922-variant-min-sig"></a>wall-first | 201 ms | 201 ms | 201 ms | median | 2 |
| <a id="wall-keygen-t10923-n16128-f10922-variant-min-sig"></a>wall-keygen | 7.73 s | 7.73 s | 7.73 s | median | 2 |
| <a id="wall-online-t10923-n16128-f10922-variant-min-sig"></a>wall-online | 201 ms | 201 ms | 201 ms | median | 50 |
| <a id="wall-online-p90-t10923-n16128-f10922-variant-min-sig"></a>wall-online-p90 | 201 ms | 201 ms | 204 ms | p90 | 50 |
