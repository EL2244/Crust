# Measured costs: threshold BLS with its seed

Not post-quantum. See the [page](../../ideas/chain/commonware.md), [chain-sim](../../commonware/sim).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 17-of-25 7-of-10 3-of-4` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 3-of-4 7-of-10 17-of-25 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-23 bash code/bench.sh chain-sim group=real 3-of-4 7-of-10` | measured, 24 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 3-of-4 7-of-10` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-5"></a>5 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 17-of-25 3-of-4 7-of-10` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-27 bash code/bench.sh chain-sim group=single 17-of-25` | measured, 28 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-55 bash code/bench.sh chain-sim group=real 17-of-25` | measured, 56 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh chain-sim group=loss 17-of-25` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh chain-sim group=late 17-of-25 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 17-of-25 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-12"></a>12 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 17-of-25` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-13"></a>13 | `taskset -c 0-15 bash code/bench.sh chain-sim group=loss 25-of-37` | measured, 16 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 25-of-37` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-15"></a>15 | `taskset -c 0-79 bash code/bench.sh chain-sim group=real 25-of-37` | measured, 80 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-16"></a>16 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-17"></a>17 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-18"></a>18 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 34-of-50` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-19"></a>19 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 34-of-50` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-20"></a>20 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 34-of-50` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-21"></a>21 | `taskset -c 0-7 bash code/bench.sh chain-sim group=loss 43-of-64` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-22"></a>22 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=1000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-23"></a>23 | `taskset -c 0-3 bash code/bench.sh chain-sim group=late 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-24"></a>24 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-25"></a>25 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=100000` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-26"></a>26 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 43-of-64` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-27"></a>27 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-28"></a>28 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-29"></a>29 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=list-certificate+` | measured, 8 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-30"></a>30 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 67-of-100` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-31"></a>31 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 67-of-100` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.61 | 9.61 | 9.62 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 2.42 kB | 2.42 kB | 2.43 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 832 B | 831 B | 836 B | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 792 B | 792 B | 794 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 798 B | 798 B | 800 B | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 4.75 ms | 4.74 ms | 4.75 ms | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 2.93 kB | 2.93 kB | 2.94 kB | median | 288 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 156 ms | 156 ms | 156 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 288 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 9.61 | 9.61 | 9.61 | median | 289 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 2.42 kB | 2.42 kB | 2.43 kB | median | 289 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 832 B | 832 B | 832 B | median | 289 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 793 B | 792 B | 794 B | median | 289 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 799 B | 798 B | 800 B | median | 289 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 4.87 ms | 4.87 ms | 4.88 ms | median | 289 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 2.94 kB | 2.93 kB | 2.94 kB | median | 289 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 156 ms | 156 ms | 156 ms | median | 289 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 289 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, group = real

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>block-rate | 9.43 | 9.42 | 9.44 | median | 284 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block | 76.4 kB | 76.3 kB | 76.5 kB | median | 284 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-blocks | 74.8 kB | 74.8 kB | 74.9 kB | median | 284 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-certificates | 792 B | 792 B | 793 B | median | 284 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-votes | 797 B | 797 B | 798 B | median | 284 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-cpu-block | 6.14 ms | 5.99 ms | 6.27 ms | median | 284 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-wire-block | 76.9 kB | 76.9 kB | 77 kB | median | 284 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality | 158 ms | 158 ms | 158 ms | median | 284 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality-p99 | 160 ms | 160 ms | 161 ms | median | 284 |
| <a id="link-lateness-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>link-lateness | 2.8 µs | 2.7 µs | 3.43 µs | median | 284 |
| <a id="pinned-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>pinned | 1 | 1 | 1 | median | 284 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.49 | 9.49 | 9.49 | median | 285 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 76.7 kB | 76.7 kB | 76.8 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 75.2 kB | 75.2 kB | 75.2 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 793 B | 793 B | 793 B | median | 285 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 799 B | 799 B | 799 B | median | 285 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 4.9 ms | 4.9 ms | 4.91 ms | median | 285 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 77.3 kB | 77.3 kB | 77.3 kB | median | 285 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 158 ms | 157 ms | 158 ms | median | 285 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 159 ms | 159 ms | 159 ms | median | 285 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 9.47 | 9.47 | 9.48 | median | 285 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 76.9 kB | 76.9 kB | 76.9 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 75.3 kB | 75.3 kB | 75.3 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 795 B | 795 B | 795 B | median | 285 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 801 B | 801 B | 801 B | median | 285 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 5.21 ms | 5.2 ms | 5.22 ms | median | 285 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 77.4 kB | 77.4 kB | 77.4 kB | median | 285 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 158 ms | 158 ms | 158 ms | median | 285 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 159 ms | 159 ms | 159 ms | median | 285 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>block-rate | 9.48 | 9.48 | 9.48 | median | 285 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block | 76.9 kB | 76.8 kB | 76.9 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 75.3 kB | 75.2 kB | 75.3 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 794 B | 794 B | 794 B | median | 285 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 800 B | 800 B | 801 B | median | 285 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-cpu-block | 5.14 ms | 5.14 ms | 5.15 ms | median | 285 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-wire-block | 77.4 kB | 77.3 kB | 77.4 kB | median | 285 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality | 158 ms | 158 ms | 158 ms | median | 285 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality-p99 | 159 ms | 159 ms | 159 ms | median | 285 |

<a id="t3-n4-f1-group-costs"></a>

## t = 3, n = 4, f = 1, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t3-n4-f1-group-costs"></a>cost-assemble | 437 µs | 437 µs | 437 µs | median | 1 |
| <a id="cost-check-t3-n4-f1-group-costs"></a>cost-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-t3-n4-f1-group-costs"></a>cost-form | 1.56 ms | 1.56 ms | 1.56 ms | median | 1 |
| <a id="cost-form-vote-t3-n4-f1-group-costs"></a>cost-form-vote | 127 µs | 127 µs | 127 µs | median | 1 |
| <a id="cost-hash-t3-n4-f1-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t3-n4-f1-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t3-n4-f1-group-costs"></a>cost-later-form | 1.56 ms | 1.56 ms | 1.56 ms | median | 1 |
| <a id="cost-later-form-vote-t3-n4-f1-group-costs"></a>cost-later-form-vote | 127 µs | 127 µs | 127 µs | median | 1 |
| <a id="cost-sign-t3-n4-f1-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t3-n4-f1-group-costs"></a>cost-single | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-vote-t3-n4-f1-group-costs"></a>cost-vote | 294 µs | 294 µs | 294 µs | median | 1 |
| <a id="cost-votes-t3-n4-f1-group-costs"></a>cost-votes | 2.03 ms | 2.03 ms | 2.03 ms | median | 1 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 9.4 | 9.4 | 9.41 | median | 282 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 5.77 kB | 5.77 kB | 5.77 kB | median | 282 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 999 B | 998 B | 1 kB | median | 282 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 2.38 kB | 2.37 kB | 2.38 kB | median | 282 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 2.39 kB | 2.39 kB | 2.4 kB | median | 282 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 6.87 ms | 6.87 ms | 6.87 ms | median | 282 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 7.25 kB | 7.25 kB | 7.26 kB | median | 282 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 160 ms | 160 ms | 160 ms | median | 282 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 160 ms | 160 ms | 160 ms | median | 282 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 9.38 | 9.38 | 9.38 | median | 279 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 5.76 kB | 5.76 kB | 5.76 kB | median | 279 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1 kB | 1 kB | 1 kB | median | 279 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 2.37 kB | 2.37 kB | 2.37 kB | median | 279 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 2.39 kB | 2.39 kB | 2.39 kB | median | 279 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 6.88 ms | 6.88 ms | 6.89 ms | median | 279 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 7.24 kB | 7.24 kB | 7.24 kB | median | 279 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 160 ms | 160 ms | 160 ms | median | 279 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 161 ms | 161 ms | 161 ms | median | 279 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, group = real

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>block-rate | 8.92 | 8.9 | 8.92 | median | 266 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block | 95.1 kB | 94.9 kB | 95.4 kB | median | 266 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-blocks | 90.3 kB | 90.1 kB | 90.6 kB | median | 266 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-certificates | 2.37 kB | 2.37 kB | 2.38 kB | median | 266 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-votes | 2.39 kB | 2.39 kB | 2.4 kB | median | 266 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-cpu-block | 8.52 ms | 8.39 ms | 8.83 ms | median | 266 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-wire-block | 96.6 kB | 96.4 kB | 96.8 kB | median | 266 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality | 166 ms | 165 ms | 166 ms | median | 266 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality-p99 | 168 ms | 167 ms | 168 ms | median | 266 |
| <a id="link-lateness-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>link-lateness | 2.5 µs | 2.5 µs | 2.53 µs | median | 266 |
| <a id="pinned-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>pinned | 1 | 1 | 1 | median | 266 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.96 | 8.96 | 8.97 | median | 270 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 95.2 kB | 95.2 kB | 95.3 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 90.5 kB | 90.4 kB | 90.5 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 2.39 kB | 2.39 kB | 2.39 kB | median | 270 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 2.4 kB | 2.4 kB | 2.4 kB | median | 270 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 7.12 ms | 7.12 ms | 7.12 ms | median | 270 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 96.7 kB | 96.7 kB | 96.8 kB | median | 270 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 165 ms | 165 ms | 165 ms | median | 270 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 165 ms | 165 ms | 165 ms | median | 270 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 8.94 | 8.94 | 8.95 | median | 267 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 95.4 kB | 95.4 kB | 95.4 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 90.7 kB | 90.7 kB | 90.7 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 2.38 kB | 2.38 kB | 2.38 kB | median | 267 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 2.4 kB | 2.4 kB | 2.4 kB | median | 267 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 7.31 ms | 7.31 ms | 7.32 ms | median | 267 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 96.9 kB | 96.9 kB | 96.9 kB | median | 267 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 165 ms | 165 ms | 165 ms | median | 267 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 166 ms | 166 ms | 166 ms | median | 267 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, span-ms = 20000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>block-rate | 8.94 | 8.94 | 8.95 | median | 536 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block | 95 kB | 94.9 kB | 95 kB | median | 536 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 90.2 kB | 90.1 kB | 90.2 kB | median | 536 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 2.39 kB | 2.39 kB | 2.39 kB | median | 536 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 2.41 kB | 2.41 kB | 2.41 kB | median | 536 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-cpu-block | 7.32 ms | 7.27 ms | 7.34 ms | median | 536 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-wire-block | 96.5 kB | 96.4 kB | 96.5 kB | median | 536 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>finality | 165 ms | 165 ms | 165 ms | median | 536 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>finality-p99 | 166 ms | 166 ms | 166 ms | median | 536 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>block-rate | 8.94 | 8.94 | 8.94 | median | 267 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block | 95.4 kB | 95.4 kB | 95.5 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 90.7 kB | 90.7 kB | 90.7 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 2.38 kB | 2.38 kB | 2.38 kB | median | 267 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 2.4 kB | 2.4 kB | 2.4 kB | median | 267 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-cpu-block | 7.23 ms | 7.21 ms | 7.25 ms | median | 267 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-wire-block | 96.9 kB | 96.9 kB | 96.9 kB | median | 267 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality | 165 ms | 165 ms | 165 ms | median | 267 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality-p99 | 166 ms | 166 ms | 166 ms | median | 267 |

<a id="t7-n10-f3-group-costs"></a>

## t = 7, n = 10, f = 3, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t7-n10-f3-group-costs"></a>cost-assemble | 781 µs | 781 µs | 781 µs | median | 1 |
| <a id="cost-check-t7-n10-f3-group-costs"></a>cost-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-t7-n10-f3-group-costs"></a>cost-form | 1.91 ms | 1.91 ms | 1.91 ms | median | 1 |
| <a id="cost-form-vote-t7-n10-f3-group-costs"></a>cost-form-vote | 127 µs | 127 µs | 127 µs | median | 1 |
| <a id="cost-hash-t7-n10-f3-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t7-n10-f3-group-costs"></a>cost-later-check | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-later-form-t7-n10-f3-group-costs"></a>cost-later-form | 1.9 ms | 1.9 ms | 1.9 ms | median | 1 |
| <a id="cost-later-form-vote-t7-n10-f3-group-costs"></a>cost-later-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-sign-t7-n10-f3-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t7-n10-f3-group-costs"></a>cost-single | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-vote-t7-n10-f3-group-costs"></a>cost-vote | 299 µs | 299 µs | 299 µs | median | 1 |
| <a id="cost-votes-t7-n10-f3-group-costs"></a>cost-votes | 2.02 ms | 2.02 ms | 2.02 ms | median | 1 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = real, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>block-rate | 8.87 | 8.87 | 8.88 | median | 266 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 266 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 266 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-certificates | 6.34 kB | 6.33 kB | 6.35 kB | median | 266 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-votes | 6.39 kB | 6.38 kB | 6.4 kB | median | 266 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-cpu-block | 12.5 ms | 12.4 ms | 12.5 ms | median | 266 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 266 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>finality | 168 ms | 168 ms | 168 ms | median | 266 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>finality-p99 | 170 ms | 170 ms | 170 ms | median | 266 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>link-lateness | 4.9 µs | 4.78 µs | 5.21 µs | median | 266 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>pinned | 1 | 1 | 1 | median | 266 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>block-rate | 8.91 | 8.91 | 8.92 | median | 267 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-blocks | 1.06 kB | 1.06 kB | 1.07 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-certificates | 6.33 kB | 6.33 kB | 6.34 kB | median | 267 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-votes | 6.38 kB | 6.38 kB | 6.39 kB | median | 267 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-cpu-block | 13.3 ms | 13.3 ms | 13.3 ms | median | 267 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 267 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality | 168 ms | 168 ms | 168 ms | median | 267 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality-p99 | 170 ms | 169 ms | 170 ms | median | 267 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>link-lateness | 4.29 µs | 4.1 µs | 5.34 µs | median | 267 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>pinned | 1 | 1 | 1 | median | 267 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>block-rate | 8.93 | 8.93 | 8.93 | median | 267 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-certificates | 6.35 kB | 6.35 kB | 6.35 kB | median | 267 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.4 kB | median | 267 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-cpu-block | 12.4 ms | 12.4 ms | 12.4 ms | median | 267 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 267 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>finality | 168 ms | 168 ms | 168 ms | median | 267 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>finality-p99 | 168 ms | 168 ms | 168 ms | median | 267 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 8.96 | 8.95 | 8.96 | median | 1613 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 14 kB | 14 kB | 14 kB | median | 1613 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 4.71 B | 4.17 B | 4.89 B | median | 1613 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 1613 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 6.43 kB | 6.43 kB | 6.43 kB | median | 1613 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 6.47 kB | 6.47 kB | 6.47 kB | median | 1613 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 12.4 ms | 12.4 ms | 12.4 ms | median | 1613 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 17.9 kB | 17.9 kB | 17.9 kB | median | 1613 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 167 ms | 167 ms | 167 ms | median | 1613 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 167 ms | 167 ms | 168 ms | median | 1613 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 8.11 | 8.04 | 8.13 | median | 1456 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 14 kB | 14 kB | 14 kB | median | 1456 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 31.2 B | 31.1 B | 32.6 B | median | 1456 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 1456 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 6.44 kB | 6.43 kB | 6.44 kB | median | 1456 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 6.42 kB | 6.42 kB | 6.42 kB | median | 1456 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 12.4 ms | 12.4 ms | 12.4 ms | median | 1456 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 17.8 kB | 17.8 kB | 17.8 kB | median | 1456 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 168 ms | 168 ms | 169 ms | median | 1456 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 226 ms | 223 ms | 226 ms | median | 1456 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 8.97 | 8.97 | 8.98 | median | 538 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 14 kB | 14 kB | 14 kB | median | 538 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 538 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 6.43 kB | 6.42 kB | 6.43 kB | median | 538 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 6.48 kB | 6.48 kB | 6.48 kB | median | 538 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 12.4 ms | 12.4 ms | 12.4 ms | median | 538 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 17.9 kB | 17.9 kB | 17.9 kB | median | 538 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 167 ms | 167 ms | 167 ms | median | 538 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 167 ms | 167 ms | 167 ms | median | 538 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 8.92 | 8.92 | 8.92 | median | 534 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 13.9 kB | 13.9 kB | 13.9 kB | median | 534 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 534 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 6.38 kB | 6.38 kB | 6.38 kB | median | 534 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 6.43 kB | 6.43 kB | 6.43 kB | median | 534 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 12.6 ms | 12.6 ms | 12.6 ms | median | 534 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 17.8 kB | 17.8 kB | 17.8 kB | median | 534 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 168 ms | 168 ms | 168 ms | median | 534 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 168 ms | 168 ms | 168 ms | median | 534 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.97 | 8.97 | 8.98 | median | 270 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.35 kB | 6.35 kB | 6.35 kB | median | 270 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.4 kB | median | 270 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.4 ms | 12.3 ms | 12.4 ms | median | 270 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 270 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 167 ms | 167 ms | 167 ms | median | 270 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 167 ms | 167 ms | 167 ms | median | 270 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 8.5 | 8.49 | 8.74 | median | 1038 |
| <a id="empty-views-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 1 | 0.5 | 1.5 | median | 1038 |
| <a id="join-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 524 | 522 | 526 | median | 1038 |
| <a id="join-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 1.06 MB | 1.02 MB | 1.12 MB | median | 1038 |
| <a id="join-bytes-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 698 kB | 688 kB | 702 kB | median | 1038 |
| <a id="join-time-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.84 s | 5.79 s | 5.97 s | median | 1038 |
| <a id="longest-gap-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 2.16 s | 1.14 s | 2.16 s | median | 1038 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = timed, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>block-rate | 8.89 | 8.89 | 8.9 | median | 267 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-certificates | 6.34 kB | 6.34 kB | 6.34 kB | median | 267 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-votes | 6.39 kB | 6.39 kB | 6.39 kB | median | 267 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-cpu-block | 12.6 ms | 12.5 ms | 12.6 ms | median | 267 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 267 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>finality | 168 ms | 168 ms | 168 ms | median | 267 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>finality-p99 | 169 ms | 169 ms | 170 ms | median | 267 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 8.95 | 8.95 | 8.95 | median | 267 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 13.8 kB | 13.8 kB | 13.8 kB | median | 267 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.07 kB | 1.07 kB | 1.07 kB | median | 267 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.34 kB | 6.33 kB | 6.34 kB | median | 267 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 6.38 kB | 6.38 kB | 6.38 kB | median | 267 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 12.4 ms | 12.3 ms | 12.4 ms | median | 267 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 17.7 kB | 17.7 kB | 17.7 kB | median | 267 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 167 ms | 167 ms | 167 ms | median | 267 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 168 ms | 168 ms | 168 ms | median | 267 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = real, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>block-rate | 7.86 | 7.86 | 7.86 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-blocks | 96.6 kB | 96.6 kB | 96.7 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-certificates | 6.33 kB | 6.33 kB | 6.33 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-bytes-block-votes | 6.4 kB | 6.39 kB | 6.41 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-cpu-block | 12.8 ms | 12.7 ms | 12.9 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>finality | 183 ms | 183 ms | 183 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>finality-p99 | 184 ms | 184 ms | 185 ms | median | 234 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>link-lateness | 3.26 µs | 3.2 µs | 3.3 µs | median | 234 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-group-single"></a>pinned | 1 | 1 | 1 | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, slow-ms = 5, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>block-rate | 7.21 | 7.12 | 7.23 | median | 215 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-bytes | 1 | 0.997 | 1 | median | 215 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 215 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-bytes-block-blocks | 96 kB | 95.8 kB | 96.4 kB | median | 215 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-bytes-block-certificates | 6.34 kB | 6.33 kB | 6.35 kB | median | 215 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-bytes-block-votes | 6.38 kB | 6.37 kB | 6.38 kB | median | 215 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-cpu | 1.73 | 1.58 | 1.83 | median | 215 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-cpu-block | 23.9 ms | 23.8 ms | 25.4 ms | median | 215 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-latency | 1.05 | 1.05 | 1.07 | median | 215 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-rate | 0.918 | 0.908 | 0.925 | median | 215 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>chain-wire-block | 113 kB | 112 kB | 113 kB | median | 215 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>finality | 193 ms | 193 ms | 197 ms | median | 215 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>finality-p99 | 200 ms | 199 ms | 202 ms | median | 215 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>link-lateness | 3.09 µs | 2.98 µs | 3.23 µs | median | 215 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-slow-ms5-group-real"></a>pinned | 1 | 1 | 1 | median | 215 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>block-rate | 7.82 | 7.82 | 7.83 | median | 235 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block | 109 kB | 108 kB | 109 kB | median | 235 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-blocks | 95.8 kB | 95.8 kB | 95.9 kB | median | 235 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-certificates | 6.33 kB | 6.32 kB | 6.34 kB | median | 235 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.41 kB | median | 235 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-cpu-block | 14.9 ms | 14.7 ms | 15.2 ms | median | 235 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-wire-block | 112 kB | 112 kB | 113 kB | median | 235 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality | 183 ms | 183 ms | 184 ms | median | 235 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality-p99 | 187 ms | 187 ms | 188 ms | median | 235 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>link-lateness | 3.61 µs | 3.61 µs | 3.67 µs | median | 235 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>pinned | 1 | 1 | 1 | median | 235 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = real, warm-ms = 8000, span-ms = 20000, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>block-rate | 5.85 | 5.4 | 6.22 | median | 348 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block | 110 kB | 109 kB | 110 kB | median | 348 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-blocks | 96.9 kB | 96.5 kB | 97 kB | median | 348 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-certificates | 6.48 kB | 6.45 kB | 6.49 kB | median | 348 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-votes | 6.41 kB | 6.38 kB | 6.42 kB | median | 348 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-cpu-block | 15.7 ms | 14.8 ms | 15.7 ms | median | 348 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-wire-block | 114 kB | 113 kB | 114 kB | median | 348 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>empty-views | 5 | 4 | 6 | median | 348 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality | 184 ms | 184 ms | 184 ms | median | 348 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality-p99 | 313 ms | 313 ms | 313 ms | median | 348 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>link-lateness | 3.45 µs | 3.4 µs | 3.69 µs | median | 348 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 1.19 s | 1.19 s | 1.19 s | median | 348 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-real-warm-ms8000-span-ms20000-group-real"></a>pinned | 1 | 1 | 1 | median | 348 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = real, warm-ms = 8000, span-ms = 20000, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>block-rate | 6.75 | 6.7 | 6.75 | median | 403 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block | 105 kB | 104 kB | 105 kB | median | 403 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-blocks | 94.9 kB | 94.6 kB | 94.9 kB | median | 403 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-certificates | 4.97 kB | 4.94 kB | 4.98 kB | median | 403 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-votes | 5 kB | 4.98 kB | 5.02 kB | median | 403 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-cpu-block | 17.1 ms | 16.8 ms | 17.1 ms | median | 403 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-wire-block | 108 kB | 108 kB | 108 kB | median | 403 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>empty-views | 59 | 57.5 | 59 | median | 403 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality | 181 ms | 181 ms | 181 ms | median | 403 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality-p99 | 190 ms | 189 ms | 191 ms | median | 403 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>link-lateness | 2.95 µs | 2.83 µs | 3.31 µs | median | 403 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 365 ms | 337 ms | 419 ms | median | 403 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-real-warm-ms8000-span-ms20000-group-real"></a>pinned | 1 | 1 | 1 | median | 403 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = real, warm-ms = 8000, span-ms = 20000, group = real

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>block-rate | 6.45 | 6.45 | 6.58 | median | 392 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block | 104 kB | 104 kB | 105 kB | median | 392 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-blocks | 94.2 kB | 93.9 kB | 94.6 kB | median | 392 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-certificates | 5.08 kB | 5.04 kB | 5.09 kB | median | 392 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-votes | 5.11 kB | 5.08 kB | 5.12 kB | median | 392 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-cpu-block | 18 ms | 16.8 ms | 18.1 ms | median | 392 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>chain-wire-block | 107 kB | 107 kB | 108 kB | median | 392 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>empty-views | 65 | 63.5 | 67 | median | 392 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality | 182 ms | 180 ms | 182 ms | median | 392 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>finality-p99 | 191 ms | 187 ms | 192 ms | median | 392 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>link-lateness | 2.82 µs | 2.7 µs | 2.92 µs | median | 392 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 493 ms | 393 ms | 576 ms | median | 392 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-real-warm-ms8000-span-ms20000-group-real"></a>pinned | 1 | 1 | 1 | median | 392 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>block-rate | 7.88 | 7.88 | 7.88 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-blocks | 96.4 kB | 96.4 kB | 96.4 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-certificates | 6.31 kB | 6.31 kB | 6.31 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-bytes-block-votes | 6.36 kB | 6.36 kB | 6.36 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>finality | 182 ms | 182 ms | 182 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-single"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.88 | 7.88 | 7.88 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 96.4 kB | 96.4 kB | 96.4 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.31 kB | 6.31 kB | 6.31 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.36 kB | 6.36 kB | 6.36 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>finality | 182 ms | 182 ms | 182 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 5.39 | 5.38 | 5.39 | median | 970 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 112 kB | 112 kB | 112 kB | median | 970 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 2.71 kB | 2.62 kB | 3.02 kB | median | 970 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 96 kB | 96 kB | 96.1 kB | median | 970 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 6.44 kB | 6.43 kB | 6.44 kB | median | 970 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 6.4 kB | 6.39 kB | 6.41 kB | median | 970 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 970 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 115 kB | 115 kB | 116 kB | median | 970 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 262 ms | 262 ms | 262 ms | median | 970 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 278 ms | 277 ms | 278 ms | median | 970 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.402 | 0.401 | 0.414 | median | 73 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 232 kB | 229 kB | 233 kB | median | 73 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 39.8 kB | 38.9 kB | 40.6 kB | median | 73 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 172 kB | 169 kB | 174 kB | median | 73 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 9.99 kB | 9.94 kB | 10.1 kB | median | 73 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 9.77 kB | 9.61 kB | 9.92 kB | median | 73 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 17.1 ms | 16.9 ms | 17.5 ms | median | 73 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 239 kB | 236 kB | 240 kB | median | 73 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 19 | 18.5 | 19.5 | median | 73 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 1.03 s | 1 s | 1.05 s | median | 73 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 2.17 s | 2.14 s | 2.32 s | median | 73 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 10 s | 8.65 s | 11.2 s | median | 73 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 7.9 | 7.9 | 7.9 | median | 474 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 474 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 96.1 kB | 95.8 kB | 96.1 kB | median | 474 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 6.43 kB | 6.42 kB | 6.43 kB | median | 474 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 6.48 kB | 6.47 kB | 6.48 kB | median | 474 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 474 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 474 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 182 ms | 182 ms | 182 ms | median | 474 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 182 ms | 182 ms | 183 ms | median | 474 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.66 | 7.63 | 7.66 | median | 687 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 687 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 96.1 kB | 96 kB | 96.2 kB | median | 687 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 6.39 kB | 6.39 kB | 6.39 kB | median | 687 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 6.44 kB | 6.44 kB | 6.45 kB | median | 687 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 12.6 ms | 12.6 ms | 12.6 ms | median | 687 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 687 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 182 ms | 182 ms | 182 ms | median | 687 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 408 ms | 408 ms | 408 ms | median | 687 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 3.24 | 3.24 | 3.24 | median | 195 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 195 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 195 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 6.35 kB | 6.35 kB | 6.35 kB | median | 195 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.4 kB | median | 195 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 12.8 ms | 12.8 ms | 12.8 ms | median | 195 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 195 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 364 ms | 364 ms | 364 ms | median | 195 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 364 ms | 364 ms | 365 ms | median | 195 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, slow-ms = 2, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>block-rate | 7.66 | 7.66 | 7.66 | median | 231 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes | 1 | 1 | 1 | median | 231 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 231 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-blocks | 96.6 kB | 96.5 kB | 96.6 kB | median | 231 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-certificates | 6.32 kB | 6.32 kB | 6.33 kB | median | 231 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-votes | 6.41 kB | 6.41 kB | 6.41 kB | median | 231 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-cpu | 1.32 | 1.32 | 1.32 | median | 231 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-cpu-block | 16.7 ms | 16.7 ms | 16.7 ms | median | 231 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-latency | 1.02 | 1.02 | 1.02 | median | 231 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-rate | 0.97 | 0.97 | 0.971 | median | 231 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 231 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>finality | 186 ms | 186 ms | 186 ms | median | 231 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>finality-p99 | 186 ms | 186 ms | 186 ms | median | 231 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, slow-ms = 5, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>block-rate | 7.33 | 7.33 | 7.33 | median | 219 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes | 1.01 | 1.01 | 1.01 | median | 219 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block | 110 kB | 110 kB | 110 kB | median | 219 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-blocks | 97.1 kB | 97.1 kB | 97.1 kB | median | 219 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-certificates | 6.31 kB | 6.31 kB | 6.31 kB | median | 219 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-votes | 6.41 kB | 6.41 kB | 6.41 kB | median | 219 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-cpu | 1.79 | 1.79 | 1.79 | median | 219 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-cpu-block | 22.7 ms | 22.7 ms | 22.7 ms | median | 219 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-latency | 1.05 | 1.05 | 1.05 | median | 219 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-rate | 0.928 | 0.928 | 0.928 | median | 219 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-wire-block | 114 kB | 114 kB | 114 kB | median | 219 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>finality | 192 ms | 192 ms | 192 ms | median | 219 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>finality-p99 | 192 ms | 192 ms | 192 ms | median | 219 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.9 | 7.9 | 7.9 | median | 237 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 237 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 237 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.34 kB | 6.34 kB | 6.34 kB | median | 237 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.39 kB | 6.38 kB | 6.39 kB | median | 237 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 237 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 237 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 182 ms | 182 ms | 182 ms | median | 237 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 183 ms | 182 ms | 183 ms | median | 237 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 6.22 | 5.88 | 6.29 | median | 1087 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 112 kB | 112 kB | 112 kB | median | 1087 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-backfill | 0 B | 0 B | 12.1 B | median | 1087 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 98.6 kB | 98.5 kB | 99 kB | median | 1087 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 6.49 kB | 6.49 kB | 6.52 kB | median | 1087 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 6.54 kB | 6.54 kB | 6.57 kB | median | 1087 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 12.5 ms | 12.5 ms | 12.6 ms | median | 1087 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 116 kB | 116 kB | 116 kB | median | 1087 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 12 | 11.5 | 14.5 | median | 1087 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 182 ms | 182 ms | 182 ms | median | 1087 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 306 ms | 306 ms | 306 ms | median | 1087 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 2.24 s | 1.77 s | 2.24 s | median | 1087 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 7.47 | 7.47 | 7.66 | median | 912 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 1 | 1 | 1.5 | median | 912 |
| <a id="join-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 465 | 464 | 468 | median | 912 |
| <a id="join-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 51.9 MB | 51.9 MB | 52.3 MB | median | 912 |
| <a id="join-bytes-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 49.6 MB | 49.5 MB | 50 MB | median | 912 |
| <a id="join-time-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.49 s | 5.48 s | 5.53 s | median | 912 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 2.18 s | 1.23 s | 2.18 s | median | 912 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.81 | 1.76 | 1.92 | median | 374 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 157 kB | 156 kB | 157 kB | median | 374 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 142 kB | 142 kB | 142 kB | median | 374 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 7.34 kB | 7.27 kB | 7.37 kB | median | 374 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 7.39 kB | 7.33 kB | 7.43 kB | median | 374 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 15.2 ms | 15 ms | 15.3 ms | median | 374 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 161 kB | 161 kB | 162 kB | median | 374 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 47.5 | 50 | median | 374 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 182 ms | 182 ms | 182 ms | median | 374 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 182 ms | 182 ms | 182 ms | median | 374 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 3.29 s | 3.29 s | 3.82 s | median | 374 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 6.63 | 6.62 | 6.73 | median | 602 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 136 kB | 136 kB | 138 kB | median | 602 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 25.1 kB | 24.8 kB | 26 kB | median | 602 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 99.4 kB | 98.3 kB | 101 kB | median | 602 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 6.4 kB | 6.39 kB | 6.4 kB | median | 602 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 5.53 kB | 5.51 kB | 5.56 kB | median | 602 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 11 ms | 11 ms | 11.1 ms | median | 602 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 140 kB | 140 kB | 141 kB | median | 602 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 602 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 183 ms | 183 ms | 183 ms | median | 602 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 330 ms | 330 ms | 331 ms | median | 602 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 286 ms | 285 ms | 357 ms | median | 602 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.8 | 6.8 | 6.83 | median | 409 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 104 kB | 104 kB | 105 kB | median | 409 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.6 kB | median | 409 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.97 kB | 4.96 kB | 4.97 kB | median | 409 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 5 kB | 4.99 kB | 5 kB | median | 409 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 14.8 ms | 14.7 ms | 14.8 ms | median | 409 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 107 kB | 107 kB | 108 kB | median | 409 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 60 | 59 | 60.5 | median | 409 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 177 ms | 177 ms | 177 ms | median | 409 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 177 ms | 177 ms | 177 ms | median | 409 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 350 ms | 323 ms | 407 ms | median | 409 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.7 | 6.62 | 6.72 | median | 400 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 105 kB | 105 kB | 105 kB | median | 400 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 94.9 kB | 94.6 kB | 94.9 kB | median | 400 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 5.04 kB | 5.02 kB | 5.09 kB | median | 400 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 5.08 kB | 5.06 kB | 5.13 kB | median | 400 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 15 ms | 14.9 ms | 15.2 ms | median | 400 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 108 kB | 108 kB | 108 kB | median | 400 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 63 | 62.5 | 66.5 | median | 400 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 177 ms | 177 ms | 177 ms | median | 400 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 177 ms | 177 ms | 177 ms | median | 400 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 463 ms | 379 ms | 548 ms | median | 400 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.7 | 5.68 | 5.72 | median | 513 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 155 kB | 155 kB | 155 kB | median | 513 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 513 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 7.39 kB | 7.37 kB | 7.4 kB | median | 513 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 7.46 kB | 7.43 kB | 7.48 kB | median | 513 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 14.9 ms | 14.8 ms | 14.9 ms | median | 513 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 160 kB | 160 kB | 160 kB | median | 513 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 70 | 70 | 71 | median | 513 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 184 ms | 184 ms | 184 ms | median | 513 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 184 ms | 184 ms | 184 ms | median | 513 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 2.24 s | 2.24 s | 2.8 s | median | 513 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = off, fault = calm, clock = table, group = table

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.91 | 7.91 | 7.91 | median | 237 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 237 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 96 kB | 96 kB | 96 kB | median | 237 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 6.33 kB | 6.33 kB | 6.33 kB | median | 237 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 6.38 kB | 6.38 kB | 6.38 kB | median | 237 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 12.6 ms | 12.6 ms | 12.6 ms | median | 237 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 237 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>finality | 182 ms | 182 ms | 182 ms | median | 237 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 182 ms | 182 ms | 182 ms | median | 237 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = timed, group = single

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>block-rate | 7.85 | 7.84 | 7.85 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block | 108 kB | 108 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-blocks | 95.6 kB | 95.6 kB | 96.2 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-certificates | 6.34 kB | 6.32 kB | 6.34 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-bytes-block-votes | 6.42 kB | 6.41 kB | 6.43 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-cpu-block | 13 ms | 12.9 ms | 13.1 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>chain-wire-block | 112 kB | 112 kB | 112 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>finality | 183 ms | 183 ms | 183 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-group-single"></a>finality-p99 | 185 ms | 184 ms | 185 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 7.88 | 7.88 | 7.88 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.31 kB | 6.31 kB | 6.31 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.4 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.7 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 183 ms | 183 ms | 183 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, span-ms = 20000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>block-rate | 7.88 | 7.88 | 7.88 | median | 471 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 471 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 471 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 6.37 kB | 6.37 kB | 6.37 kB | median | 471 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 6.44 kB | 6.44 kB | 6.44 kB | median | 471 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-cpu-block | 12.8 ms | 12.8 ms | 12.8 ms | median | 471 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 471 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>finality | 183 ms | 183 ms | 183 ms | median | 471 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-span-ms20000-group-timed"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 471 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>block-rate | 7.88 | 7.87 | 7.88 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block | 109 kB | 109 kB | 109 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 96.4 kB | 96.4 kB | 96.4 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 6.32 kB | 6.31 kB | 6.32 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 6.4 kB | 6.4 kB | 6.4 kB | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-cpu-block | 12.9 ms | 12.9 ms | 12.9 ms | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-wire-block | 113 kB | 113 kB | 113 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality | 183 ms | 183 ms | 183 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality-p99 | 183 ms | 183 ms | 185 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 1.85 | 1.73 | 1.97 | median | 153 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 156 kB | 156 kB | 158 kB | median | 153 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 143 kB | median | 153 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 7.27 kB | 7.2 kB | 7.36 kB | median | 153 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 7.33 kB | 7.26 kB | 7.42 kB | median | 153 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 15.2 ms | 15.1 ms | 15.5 ms | median | 153 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 161 kB | 161 kB | 162 kB | median | 153 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 20 | 18.5 | 22 | median | 153 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 183 ms | 183 ms | 183 ms | median | 153 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 153 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 2.24 s | 2.24 s | 3.29 s | median | 153 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.75 | 6.62 | 6.88 | median | 405 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 138 kB | 137 kB | 139 kB | median | 405 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 25.4 kB | 23.5 kB | 25.7 kB | median | 405 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 101 kB | 99.8 kB | 104 kB | median | 405 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 6.37 kB | 6.36 kB | 6.37 kB | median | 405 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 5.54 kB | 5.52 kB | 5.61 kB | median | 405 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 11.1 ms | 11.1 ms | 11.3 ms | median | 405 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 142 kB | 141 kB | 143 kB | median | 405 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 405 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 183 ms | 183 ms | 183 ms | median | 405 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 331 ms | 330 ms | 331 ms | median | 405 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 231 ms | 231 ms | 258 ms | median | 405 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.8 | 6.8 | 6.83 | median | 409 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 104 kB | 104 kB | 104 kB | median | 409 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.2 kB | median | 409 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 4.96 kB | 4.95 kB | 4.97 kB | median | 409 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 4.99 kB | 4.97 kB | 4.99 kB | median | 409 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 14.7 ms | 14.6 ms | 14.7 ms | median | 409 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 107 kB | 107 kB | 107 kB | median | 409 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 59 | 58.5 | 60 | median | 409 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 177 ms | 177 ms | 177 ms | median | 409 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 409 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 351 ms | 323 ms | 408 ms | median | 409 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 6.8 | 6.8 | 6.83 | median | 409 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 104 kB | 104 kB | 104 kB | median | 409 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.2 kB | median | 409 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 4.96 kB | 4.95 kB | 4.97 kB | median | 409 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 4.99 kB | 4.97 kB | 4.99 kB | median | 409 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 14.9 ms | 14.8 ms | 14.9 ms | median | 409 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 107 kB | 107 kB | 107 kB | median | 409 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 59 | 58.5 | 60 | median | 409 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 177 ms | 177 ms | 177 ms | median | 409 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 178 ms | 178 ms | 180 ms | median | 409 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 351 ms | 323 ms | 408 ms | median | 409 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.7 | 6.62 | 6.7 | median | 399 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 105 kB | 104 kB | 105 kB | median | 399 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.6 kB | median | 399 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 5.03 kB | 5.02 kB | 5.08 kB | median | 399 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 5.08 kB | 5.07 kB | 5.12 kB | median | 399 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 14.9 ms | 14.9 ms | 15.1 ms | median | 399 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 108 kB | 108 kB | 108 kB | median | 399 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 63 | 62.5 | 66.5 | median | 399 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 177 ms | 177 ms | 177 ms | median | 399 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 399 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 464 ms | 379 ms | 548 ms | median | 399 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 6.7 | 6.62 | 6.7 | median | 399 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 105 kB | 104 kB | 105 kB | median | 399 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 94.2 kB | 94.2 kB | 94.6 kB | median | 399 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 5.03 kB | 5.02 kB | 5.08 kB | median | 399 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 5.08 kB | 5.07 kB | 5.12 kB | median | 399 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 15.1 ms | 15.1 ms | 15.2 ms | median | 399 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 108 kB | 108 kB | 108 kB | median | 399 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 63 | 62.5 | 66.5 | median | 399 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 177 ms | 177 ms | 177 ms | median | 399 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 399 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 464 ms | 380 ms | 549 ms | median | 399 |

<a id="t17-n25-f8-group-costs"></a>

## t = 17, n = 25, f = 8, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t17-n25-f8-group-costs"></a>cost-assemble | 1.74 ms | 1.74 ms | 1.74 ms | median | 1 |
| <a id="cost-check-t17-n25-f8-group-costs"></a>cost-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-t17-n25-f8-group-costs"></a>cost-form | 2.86 ms | 2.86 ms | 2.86 ms | median | 1 |
| <a id="cost-form-vote-t17-n25-f8-group-costs"></a>cost-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-hash-t17-n25-f8-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t17-n25-f8-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t17-n25-f8-group-costs"></a>cost-later-form | 2.85 ms | 2.85 ms | 2.85 ms | median | 1 |
| <a id="cost-later-form-vote-t17-n25-f8-group-costs"></a>cost-later-form-vote | 129 µs | 129 µs | 129 µs | median | 1 |
| <a id="cost-sign-t17-n25-f8-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t17-n25-f8-group-costs"></a>cost-single | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-vote-t17-n25-f8-group-costs"></a>cost-vote | 290 µs | 290 µs | 290 µs | median | 1 |
| <a id="cost-votes-t17-n25-f8-group-costs"></a>cost-votes | 2.04 ms | 2.04 ms | 2.04 ms | median | 1 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 8.69 | 8.69 | 8.7 | median | 1566 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 20.4 kB | 20.4 kB | 20.5 kB | median | 1566 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 4.43 B | 4.36 B | 5.24 B | median | 1566 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 1566 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 9.65 kB | 9.65 kB | 9.66 kB | median | 1566 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 9.7 kB | 9.7 kB | 9.71 kB | median | 1566 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 16.3 ms | 16.3 ms | 16.3 ms | median | 1566 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 26.3 kB | 26.3 kB | 26.3 kB | median | 1566 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 172 ms | 172 ms | 172 ms | median | 1566 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 172 ms | 172 ms | 172 ms | median | 1566 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 7.78 | 7.72 | 7.85 | median | 1403 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 20.4 kB | 20.4 kB | 20.4 kB | median | 1403 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 30.8 B | 30.1 B | 31 B | median | 1403 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 1403 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 9.65 kB | 9.65 kB | 9.65 kB | median | 1403 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 9.64 kB | 9.64 kB | 9.64 kB | median | 1403 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 16.3 ms | 16.3 ms | 16.3 ms | median | 1403 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 26.2 kB | 26.2 kB | 26.2 kB | median | 1403 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 177 ms | 176 ms | 178 ms | median | 1403 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 239 ms | 231 ms | 241 ms | median | 1403 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 8.72 | 8.72 | 8.72 | median | 525 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 20.5 kB | 20.5 kB | 20.5 kB | median | 525 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 525 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 9.66 kB | 9.66 kB | 9.66 kB | median | 525 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 9.73 kB | 9.73 kB | 9.73 kB | median | 525 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 16.3 ms | 16.3 ms | 16.3 ms | median | 525 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 26.3 kB | 26.3 kB | 26.3 kB | median | 525 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 172 ms | 172 ms | 172 ms | median | 525 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 172 ms | 172 ms | 172 ms | median | 525 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.72 | 8.72 | 8.72 | median | 261 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 20.1 kB | 20.1 kB | 20.1 kB | median | 261 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 261 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 9.49 kB | 9.49 kB | 9.49 kB | median | 261 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 9.56 kB | 9.56 kB | 9.56 kB | median | 261 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 16.3 ms | 16.3 ms | 16.3 ms | median | 261 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 25.9 kB | 25.9 kB | 25.9 kB | median | 261 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 172 ms | 172 ms | 172 ms | median | 261 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 172 ms | 172 ms | 172 ms | median | 261 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 8.72 | 8.72 | 8.72 | median | 1047 |
| <a id="empty-views-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0 | median | 1047 |
| <a id="join-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 516 | 514 | 518 | median | 1047 |
| <a id="join-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 1.4 MB | 1.37 MB | 1.42 MB | median | 1047 |
| <a id="join-bytes-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 682 kB | 679 kB | 688 kB | median | 1047 |
| <a id="join-time-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.63 s | 5.48 s | 5.86 s | median | 1047 |
| <a id="longest-gap-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 115 ms | 115 ms | 115 ms | median | 1047 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 8.69 | 8.69 | 8.69 | median | 261 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 20.2 kB | 20.2 kB | 20.2 kB | median | 261 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.08 kB | 1.08 kB | 1.08 kB | median | 261 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 9.52 kB | 9.51 kB | 9.52 kB | median | 261 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 9.59 kB | 9.59 kB | 9.59 kB | median | 261 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 16.4 ms | 16.3 ms | 16.4 ms | median | 261 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 26 kB | 26 kB | 26 kB | median | 261 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 172 ms | 172 ms | 172 ms | median | 261 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 173 ms | 173 ms | 173 ms | median | 261 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, group = real

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>block-rate | 7.1 | 7.1 | 7.1 | median | 213 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block | 117 kB | 116 kB | 117 kB | median | 213 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 97.5 kB | median | 213 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-certificates | 9.51 kB | 9.5 kB | 9.51 kB | median | 213 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-bytes-block-votes | 9.58 kB | 9.58 kB | 9.58 kB | median | 213 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-cpu-block | 19.6 ms | 19.4 ms | 19.6 ms | median | 213 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>chain-wire-block | 122 kB | 122 kB | 122 kB | median | 213 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality | 198 ms | 198 ms | 198 ms | median | 213 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>finality-p99 | 204 ms | 203 ms | 204 ms | median | 213 |
| <a id="link-lateness-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>link-lateness | 9.9 µs | 9.81 µs | 11.2 µs | median | 213 |
| <a id="pinned-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-group-real"></a>pinned | 1 | 1 | 1 | median | 213 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 5.07 | 5.07 | 5.07 | median | 913 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 120 kB | 120 kB | 121 kB | median | 913 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 3.68 kB | 3.4 kB | 4.02 kB | median | 913 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 97.4 kB | median | 913 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 9.65 kB | 9.65 kB | 9.65 kB | median | 913 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 9.56 kB | 9.55 kB | 9.57 kB | median | 913 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 16.6 ms | 16.6 ms | 16.6 ms | median | 913 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 126 kB | 126 kB | 126 kB | median | 913 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 267 ms | 267 ms | 267 ms | median | 913 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 339 ms | 315 ms | 354 ms | median | 913 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.317 | 0.292 | 0.342 | median | 55 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 285 kB | 272 kB | 303 kB | median | 55 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 39.7 kB | 39.3 kB | 41.9 kB | median | 55 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 210 kB | 200 kB | 224 kB | median | 55 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 17.1 kB | 16.4 kB | 18.2 kB | median | 55 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 17.5 kB | 16.5 kB | 18.9 kB | median | 55 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 26.4 ms | 25.2 ms | 27.8 ms | median | 55 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 297 kB | 284 kB | 317 kB | median | 55 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 23 | 22.5 | 23 | median | 55 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 1.02 s | 1.01 s | 1.04 s | median | 55 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 2.21 s | 2.19 s | 2.44 s | median | 55 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 12.3 s | 9.78 s | 14.9 s | median | 55 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 7.23 | 7.23 | 7.23 | median | 434 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 116 kB | 116 kB | 117 kB | median | 434 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 97 kB | 97 kB | 97.4 kB | median | 434 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 9.64 kB | 9.64 kB | 9.64 kB | median | 434 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 9.71 kB | 9.71 kB | 9.73 kB | median | 434 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 16.6 ms | 16.6 ms | 16.6 ms | median | 434 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 122 kB | 122 kB | 123 kB | median | 434 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 195 ms | 195 ms | 195 ms | median | 434 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 196 ms | 196 ms | 196 ms | median | 434 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.23 | 7.23 | 7.23 | median | 216 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 116 kB | 116 kB | 116 kB | median | 216 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 97 kB | 97 kB | 97 kB | median | 216 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 9.47 kB | 9.47 kB | 9.47 kB | median | 216 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 9.54 kB | 9.54 kB | 9.54 kB | median | 216 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 16.7 ms | 16.7 ms | 16.7 ms | median | 216 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 122 kB | 122 kB | 122 kB | median | 216 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 195 ms | 195 ms | 195 ms | median | 216 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 196 ms | 196 ms | 196 ms | median | 216 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 6.33 | 5.89 | 6.47 | median | 1103 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 118 kB | 118 kB | 119 kB | median | 1103 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-backfill | 0 B | 0 B | 8.28 B | median | 1103 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 98.7 kB | 98.4 kB | 99.2 kB | median | 1103 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 9.7 kB | 9.68 kB | 9.73 kB | median | 1103 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 9.77 kB | 9.75 kB | 9.8 kB | median | 1103 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 16.5 ms | 16.5 ms | 16.6 ms | median | 1103 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 124 kB | 124 kB | 125 kB | median | 1103 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 7 | 6 | 10.5 | median | 1103 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 195 ms | 195 ms | 195 ms | median | 1103 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 329 ms | 329 ms | 329 ms | median | 1103 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 1.2 s | 1.2 s | 2.78 s | median | 1103 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 7.2 | 7.11 | 7.21 | median | 858 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0.5 | median | 858 |
| <a id="join-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 430 | 430 | 432 | median | 858 |
| <a id="join-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 51.8 MB | 50.4 MB | 51.8 MB | median | 858 |
| <a id="join-bytes-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 48.4 MB | 47.3 MB | 49 MB | median | 858 |
| <a id="join-time-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.1 s | 4.99 s | 5.78 s | median | 858 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 290 ms | 214 ms | 742 ms | median | 858 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.57 | 1.41 | 1.74 | median | 300 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 167 kB | 166 kB | 167 kB | median | 300 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 300 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 11.2 kB | 11 kB | 11.5 kB | median | 300 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 11.3 kB | 11.1 kB | 11.6 kB | median | 300 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 20.6 ms | 20.1 ms | 21.2 ms | median | 300 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 174 kB | 173 kB | 175 kB | median | 300 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 47 | 46.5 | 47 | median | 300 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 195 ms | 195 ms | 195 ms | median | 300 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 196 ms | 196 ms | 196 ms | median | 300 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 4.37 s | 3.84 s | 4.37 s | median | 300 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 6.1 | 6.1 | 6.25 | median | 558 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 145 kB | 142 kB | 146 kB | median | 558 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 28.4 kB | 26.4 kB | 32 kB | median | 558 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 101 kB | 94 kB | 102 kB | median | 558 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 9.61 kB | 9.59 kB | 9.61 kB | median | 558 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 8.32 kB | 8.05 kB | 8.33 kB | median | 558 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 14.3 ms | 14 ms | 14.5 ms | median | 558 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 150 kB | 148 kB | 152 kB | median | 558 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 558 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 196 ms | 196 ms | 217 ms | median | 558 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 341 ms | 313 ms | 341 ms | median | 558 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 299 ms | 270 ms | 299 ms | median | 558 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.5 | 6.25 | 6.53 | median | 381 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 112 kB | 111 kB | 112 kB | median | 381 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 95.7 kB | 96.5 kB | median | 381 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 7.34 kB | 7.33 kB | 7.6 kB | median | 381 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 7.38 kB | 7.36 kB | 7.65 kB | median | 381 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 19 ms | 18.9 ms | 19.8 ms | median | 381 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 116 kB | 115 kB | 117 kB | median | 381 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 51 | 51 | 62 | median | 381 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 187 ms | 187 ms | 187 ms | median | 381 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 381 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 310 ms | 309 ms | 454 ms | median | 381 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.45 | 6.25 | 6.65 | median | 387 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 112 kB | 111 kB | 112 kB | median | 387 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.5 kB | median | 387 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 7.4 kB | 7.21 kB | 7.58 kB | median | 387 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 7.46 kB | 7.27 kB | 7.65 kB | median | 387 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 19.1 ms | 18.5 ms | 19.7 ms | median | 387 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 116 kB | 116 kB | 117 kB | median | 387 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 52 | 44 | 60.5 | median | 387 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 187 ms | 187 ms | 187 ms | median | 387 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 387 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 309 ms | 309 ms | 338 ms | median | 387 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.07 | 5 | 5.17 | median | 458 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 458 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 145 kB | median | 458 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 11.1 kB | 11.1 kB | 11.4 kB | median | 458 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 11.2 kB | 11.1 kB | 11.5 kB | median | 458 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 19.5 ms | 19.5 ms | 20.2 ms | median | 458 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 174 kB | 174 kB | 175 kB | median | 458 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 63 | 62 | 75 | median | 458 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 197 ms | 197 ms | 197 ms | median | 458 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 198 ms | 198 ms | 198 ms | median | 458 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 3.31 s | 2.78 s | 3.84 s | median | 458 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 7.21 | 7.2 | 7.21 | median | 216 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 116 kB | 116 kB | 116 kB | median | 216 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 97.3 kB | 97.3 kB | 97.4 kB | median | 216 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 9.5 kB | 9.49 kB | 9.5 kB | median | 216 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 9.57 kB | 9.57 kB | 9.57 kB | median | 216 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 16.9 ms | 16.9 ms | 17 ms | median | 216 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 122 kB | 122 kB | 122 kB | median | 216 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 196 ms | 196 ms | 196 ms | median | 216 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 216 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = timed

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>block-rate | 7.21 | 7.21 | 7.21 | median | 216 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block | 116 kB | 116 kB | 116 kB | median | 216 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 97.3 kB | 97.3 kB | 97.3 kB | median | 216 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 9.49 kB | 9.49 kB | 9.5 kB | median | 216 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 9.57 kB | 9.57 kB | 9.57 kB | median | 216 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-cpu-block | 16.9 ms | 16.9 ms | 17 ms | median | 216 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-wire-block | 122 kB | 122 kB | 122 kB | median | 216 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality | 196 ms | 196 ms | 196 ms | median | 216 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 216 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 1.72 | 1.41 | 1.78 | median | 125 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 166 kB | 166 kB | 167 kB | median | 125 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 125 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 11 kB | 10.9 kB | 11.5 kB | median | 125 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 11.1 kB | 11 kB | 11.6 kB | median | 125 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 20.4 ms | 20.2 ms | 21.6 ms | median | 125 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 173 kB | 173 kB | 175 kB | median | 125 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 19 | 18.5 | 20 | median | 125 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 196 ms | 196 ms | 196 ms | median | 125 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 125 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 4.37 s | 3.84 s | 4.37 s | median | 125 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.15 | 6.12 | 6.2 | median | 370 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 139 kB | 138 kB | 145 kB | median | 370 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 27.4 kB | 25.9 kB | 30.9 kB | median | 370 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 93.8 kB | 89.4 kB | 101 kB | median | 370 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 9.56 kB | 9.54 kB | 9.58 kB | median | 370 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 8 kB | 7.86 kB | 8.26 kB | median | 370 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 14.1 ms | 14 ms | 14.8 ms | median | 370 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 144 kB | 143 kB | 150 kB | median | 370 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 370 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 197 ms | 197 ms | 218 ms | median | 370 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 342 ms | 314 ms | 342 ms | median | 370 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 298 ms | 270 ms | 299 ms | median | 370 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.45 | 6.2 | 6.47 | median | 378 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 112 kB | 111 kB | 112 kB | median | 378 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 95.7 kB | 96.5 kB | median | 378 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 7.37 kB | 7.34 kB | 7.62 kB | median | 378 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 7.43 kB | 7.4 kB | 7.7 kB | median | 378 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 19.3 ms | 19.3 ms | 20.2 ms | median | 378 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 116 kB | 116 kB | 117 kB | median | 378 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 51 | 51 | 62 | median | 378 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 188 ms | 188 ms | 188 ms | median | 378 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 190 ms | 189 ms | 191 ms | median | 378 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 311 ms | 311 ms | 456 ms | median | 378 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 6.45 | 6.2 | 6.47 | median | 378 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 112 kB | 111 kB | 112 kB | median | 378 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 96.1 kB | 95.7 kB | 96.5 kB | median | 378 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 7.37 kB | 7.34 kB | 7.62 kB | median | 378 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 7.43 kB | 7.4 kB | 7.68 kB | median | 378 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 19.3 ms | 19.2 ms | 20.1 ms | median | 378 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 116 kB | 116 kB | 117 kB | median | 378 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 51 | 51 | 62 | median | 378 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 188 ms | 188 ms | 188 ms | median | 378 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 188 ms | 188 ms | 191 ms | median | 378 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 310 ms | 310 ms | 455 ms | median | 378 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = timed, warm-ms = 8000, span-ms = 20000, group = locked

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.45 | 6.25 | 6.65 | median | 387 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 111 kB | 110 kB | 111 kB | median | 387 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 95.8 kB | 96.1 kB | median | 387 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 7.37 kB | 7.19 kB | 7.57 kB | median | 387 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 7.41 kB | 7.23 kB | 7.6 kB | median | 387 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 19.3 ms | 18.9 ms | 19.9 ms | median | 387 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 116 kB | 115 kB | 116 kB | median | 387 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 52 | 44 | 61 | median | 387 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality | 188 ms | 188 ms | 188 ms | median | 387 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 189 ms | 189 ms | 190 ms | median | 387 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 311 ms | 311 ms | 340 ms | median | 387 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = timed, warm-ms = 8000, span-ms = 20000, group = timed

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>block-rate | 6.45 | 6.22 | 6.65 | median | 386 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block | 111 kB | 111 kB | 112 kB | median | 386 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.5 kB | median | 386 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-certificates | 7.37 kB | 7.2 kB | 7.58 kB | median | 386 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-bytes-block-votes | 7.42 kB | 7.25 kB | 7.64 kB | median | 386 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-cpu-block | 19.3 ms | 18.7 ms | 19.9 ms | median | 386 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>chain-wire-block | 116 kB | 115 kB | 117 kB | median | 386 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>empty-views | 52 | 44 | 61 | median | 386 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality | 188 ms | 188 ms | 188 ms | median | 386 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>finality-p99 | 188 ms | 188 ms | 190 ms | median | 386 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-timed-warm-ms8000-span-ms20000-group-timed"></a>longest-gap | 310 ms | 310 ms | 339 ms | median | 386 |

<a id="t25-n37-f12-group-costs"></a>

## t = 25, n = 37, f = 12, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t25-n37-f12-group-costs"></a>cost-assemble | 2.29 ms | 2.29 ms | 2.29 ms | median | 1 |
| <a id="cost-check-t25-n37-f12-group-costs"></a>cost-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-t25-n37-f12-group-costs"></a>cost-form | 3.41 ms | 3.41 ms | 3.41 ms | median | 1 |
| <a id="cost-form-vote-t25-n37-f12-group-costs"></a>cost-form-vote | 127 µs | 127 µs | 127 µs | median | 1 |
| <a id="cost-hash-t25-n37-f12-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t25-n37-f12-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t25-n37-f12-group-costs"></a>cost-later-form | 3.4 ms | 3.4 ms | 3.4 ms | median | 1 |
| <a id="cost-later-form-vote-t25-n37-f12-group-costs"></a>cost-later-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-sign-t25-n37-f12-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t25-n37-f12-group-costs"></a>cost-single | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-vote-t25-n37-f12-group-costs"></a>cost-vote | 282 µs | 282 µs | 282 µs | median | 1 |
| <a id="cost-votes-t25-n37-f12-group-costs"></a>cost-votes | 2.04 ms | 2.04 ms | 2.04 ms | median | 1 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.2 | 7.1 | 7.27 | median | 647 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 27.3 kB | 27.3 kB | 27.3 kB | median | 647 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 647 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 13.1 kB | 13.1 kB | 13.1 kB | median | 647 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 13.2 kB | 13.2 kB | 13.2 kB | median | 647 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 20.5 ms | 20.5 ms | 20.5 ms | median | 647 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 35.2 kB | 35.2 kB | 35.3 kB | median | 647 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 222 ms | 222 ms | 222 ms | median | 647 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 647 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 7.01 | 6.95 | 7.15 | median | 424 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 27.2 kB | 27.2 kB | 27.2 kB | median | 424 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 424 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 13 kB | 13 kB | 13 kB | median | 424 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 13.1 kB | 13.1 kB | 13.1 kB | median | 424 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 20.5 ms | 20.5 ms | 20.5 ms | median | 424 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 35.2 kB | 35.1 kB | 35.2 kB | median | 424 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 222 ms | 222 ms | 224 ms | median | 424 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 424 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 7.04 | 6.97 | 7.16 | median | 425 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 27.2 kB | 27.1 kB | 27.2 kB | median | 425 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 425 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 13 kB | 13 kB | 13 kB | median | 425 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 13.1 kB | 13.1 kB | 13.1 kB | median | 425 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 20.5 ms | 20.5 ms | 20.5 ms | median | 425 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 35.1 kB | 35.1 kB | 35.1 kB | median | 425 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 222 ms | 222 ms | 223 ms | median | 425 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 425 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, window = linux, idle-from-ms = 90000, warm-ms = 150000, span-ms = 30000, group = stress

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>block-rate | 6.94 | 6.91 | 7 | median | 626 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block | 124 kB | 124 kB | 124 kB | median | 626 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 97.9 kB | 97.7 kB | 98 kB | median | 626 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 13.1 kB | 13.1 kB | 13.1 kB | median | 626 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 13.2 kB | 13.2 kB | 13.2 kB | median | 626 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-cpu-block | 20.6 ms | 20.6 ms | 20.7 ms | median | 626 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-wire-block | 132 kB | 132 kB | 132 kB | median | 626 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>finality | 225 ms | 225 ms | 225 ms | median | 626 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 626 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 1.9 | 1.89 | 1.91 | median | 169 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 146 kB | 145 kB | 147 kB | median | 169 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 22.8 kB | 22.8 kB | 22.9 kB | median | 169 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98.2 kB | 97.5 kB | 98.6 kB | median | 169 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 12.8 kB | 12.8 kB | 12.9 kB | median | 169 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 12.3 kB | 12.3 kB | 12.4 kB | median | 169 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 19.4 ms | 19.4 ms | 19.6 ms | median | 169 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 154 kB | 153 kB | 155 kB | median | 169 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 604 ms | 603 ms | 607 ms | median | 169 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 942 ms | 925 ms | 949 ms | median | 169 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 5.45 | 5.44 | 5.6 | median | 333 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 124 kB | 124 kB | 125 kB | median | 333 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.2 kB | 98.1 kB | 98.8 kB | median | 333 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 12.9 kB | 12.9 kB | 13 kB | median | 333 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 13 kB | 13 kB | 13.1 kB | median | 333 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 20.7 ms | 20.7 ms | 20.8 ms | median | 333 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 132 kB | 132 kB | 133 kB | median | 333 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 263 ms | 261 ms | 263 ms | median | 333 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 315 ms | 315 ms | 315 ms | median | 333 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 6.9 | 6.85 | 7.04 | median | 417 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 124 kB | 124 kB | 124 kB | median | 417 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.1 kB | 97.9 kB | 98.1 kB | median | 417 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 13 kB | 12.9 kB | 13 kB | median | 417 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 13.1 kB | 13 kB | 13.1 kB | median | 417 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 20.7 ms | 20.6 ms | 20.7 ms | median | 417 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 132 kB | 132 kB | 132 kB | median | 417 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 225 ms | 225 ms | 226 ms | median | 417 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 281 ms | 281 ms | 281 ms | median | 417 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, span-ms = 20000, group = locked

[Run 20](#run-20)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>block-rate | 5.44 | 5.43 | 5.59 | median | 333 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-bytes-block | 124 kB | 124 kB | 124 kB | median | 333 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 98.2 kB | 97.8 kB | 98.4 kB | median | 333 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 12.9 kB | 12.9 kB | 12.9 kB | median | 333 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-bytes-block-votes | 13 kB | 13 kB | 13 kB | median | 333 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-cpu-block | 21.1 ms | 21 ms | 21.2 ms | median | 333 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>chain-wire-block | 132 kB | 132 kB | 132 kB | median | 333 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>finality | 264 ms | 262 ms | 264 ms | median | 333 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-timed-span-ms20000-group-locked"></a>finality-p99 | 316 ms | 316 ms | 316 ms | median | 333 |

<a id="t34-n50-f16-group-costs"></a>

## t = 34, n = 50, f = 16, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t34-n50-f16-group-costs"></a>cost-assemble | 2.63 ms | 2.63 ms | 2.63 ms | median | 1 |
| <a id="cost-check-t34-n50-f16-group-costs"></a>cost-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-form-t34-n50-f16-group-costs"></a>cost-form | 3.75 ms | 3.75 ms | 3.75 ms | median | 1 |
| <a id="cost-form-vote-t34-n50-f16-group-costs"></a>cost-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-hash-t34-n50-f16-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t34-n50-f16-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t34-n50-f16-group-costs"></a>cost-later-form | 3.75 ms | 3.75 ms | 3.75 ms | median | 1 |
| <a id="cost-later-form-vote-t34-n50-f16-group-costs"></a>cost-later-form-vote | 129 µs | 129 µs | 129 µs | median | 1 |
| <a id="cost-sign-t34-n50-f16-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t34-n50-f16-group-costs"></a>cost-single | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-vote-t34-n50-f16-group-costs"></a>cost-vote | 263 µs | 263 µs | 263 µs | median | 1 |
| <a id="cost-votes-t34-n50-f16-group-costs"></a>cost-votes | 2.07 ms | 2.07 ms | 2.07 ms | median | 1 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 21](#run-21)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 8.2 | 8.2 | 8.21 | median | 1476 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 35 kB | 35 kB | 35 kB | median | 1476 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 2.94 B | 2.75 B | 3.16 B | median | 1476 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 1476 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 16.9 kB | 16.9 kB | 16.9 kB | median | 1476 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 17 kB | 17 kB | 17 kB | median | 1476 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 24.4 ms | 24.4 ms | 24.4 ms | median | 1476 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 45.2 kB | 45.2 kB | 45.2 kB | median | 1476 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 182 ms | 182 ms | 182 ms | median | 1476 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 182 ms | 182 ms | 186 ms | median | 1476 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 21](#run-21)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 7.42 | 7.4 | 7.48 | median | 1341 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 35 kB | 35 kB | 35 kB | median | 1341 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 21.9 B | 21.1 B | 22 B | median | 1341 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.1 kB | median | 1341 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 16.9 kB | 16.9 kB | 16.9 kB | median | 1341 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 17 kB | 17 kB | 17 kB | median | 1341 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 24.5 ms | 24.5 ms | 24.5 ms | median | 1341 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 45.1 kB | 45.1 kB | 45.1 kB | median | 1341 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 187 ms | 187 ms | 189 ms | median | 1341 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 222 ms | 222 ms | 222 ms | median | 1341 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 21](#run-21)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 8.24 | 8.24 | 8.24 | median | 495 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 35 kB | 35 kB | 35 kB | median | 495 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 495 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 16.9 kB | 16.9 kB | 16.9 kB | median | 495 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 17 kB | 17 kB | 17 kB | median | 495 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 24.4 ms | 24.4 ms | 24.4 ms | median | 495 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 45.2 kB | 45.2 kB | 45.2 kB | median | 495 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 182 ms | 182 ms | 182 ms | median | 495 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 182 ms | 182 ms | 182 ms | median | 495 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 8.09 | 8.09 | 8.09 | median | 486 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 34.7 kB | 34.7 kB | 34.7 kB | median | 486 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 486 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 16.8 kB | 16.8 kB | 16.8 kB | median | 486 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 16.9 kB | 16.8 kB | 16.9 kB | median | 486 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 25.1 ms | 25.1 ms | 25.1 ms | median | 486 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 44.9 kB | 44.8 kB | 44.9 kB | median | 486 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 185 ms | 185 ms | 185 ms | median | 486 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 185 ms | 185 ms | 185 ms | median | 486 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 8.24 | 8.24 | 8.24 | median | 246 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 34.5 kB | 34.5 kB | 34.5 kB | median | 246 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 246 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 246 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 246 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 24.4 ms | 24.4 ms | 24.4 ms | median | 246 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 44.7 kB | 44.7 kB | 44.7 kB | median | 246 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 182 ms | 182 ms | 182 ms | median | 246 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 182 ms | 182 ms | 182 ms | median | 246 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 8.25 | 8.04 | 8.25 | median | 973 |
| <a id="empty-views-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0.5 | median | 973 |
| <a id="join-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 489 | 488 | 490 | median | 973 |
| <a id="join-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 1.67 MB | 1.48 MB | 1.68 MB | median | 973 |
| <a id="join-bytes-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 649 kB | 647 kB | 649 kB | median | 973 |
| <a id="join-time-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.37 s | 5.35 s | 5.39 s | median | 973 |
| <a id="longest-gap-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 122 ms | 122 ms | 1.15 s | median | 973 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 24](#run-24)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 8.21 | 8.21 | 8.21 | median | 246 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 34.4 kB | 34.4 kB | 34.6 kB | median | 246 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.1 kB | median | 246 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.7 kB | median | 246 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 16.7 kB | 16.7 kB | 16.8 kB | median | 246 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 25.1 ms | 24.9 ms | 25.1 ms | median | 246 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 44.6 kB | 44.6 kB | 44.8 kB | median | 246 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 182 ms | 182 ms | 182 ms | median | 246 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 183 ms | 183 ms | 183 ms | median | 246 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.06 | 6.06 | 6.06 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 131 kB | 131 kB | 131 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 97.6 kB | 97.6 kB | 97.6 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.7 kB | 16.7 kB | 16.7 kB | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 24.9 ms | 24.9 ms | 24.9 ms | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 141 kB | 141 kB | 141 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>finality | 225 ms | 225 ms | 225 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 226 ms | 226 ms | 226 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, span-ms = 20000, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>block-rate | 1.56 | 1.56 | 1.56 | median | 93 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block | 131 kB | 131 kB | 131 kB | median | 93 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.1 kB | 98.1 kB | 98.1 kB | median | 93 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 93 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-bytes-block-votes | 16.7 kB | 16.7 kB | 16.7 kB | median | 93 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-cpu-block | 25.3 ms | 25.3 ms | 25.3 ms | median | 93 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>chain-wire-block | 142 kB | 142 kB | 142 kB | median | 93 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality | 704 ms | 704 ms | 704 ms | median | 93 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-span-ms20000-group-table"></a>finality-p99 | 704 ms | 704 ms | 704 ms | median | 93 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, slow-ms = 2, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>block-rate | 5.94 | 5.94 | 5.94 | median | 177 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes | 1 | 1 | 1 | median | 177 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block | 133 kB | 133 kB | 133 kB | median | 177 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-blocks | 99.5 kB | 99.5 kB | 99.5 kB | median | 177 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 177 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 177 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-cpu | 1.17 | 1.17 | 1.17 | median | 177 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-cpu-block | 29.1 ms | 29.1 ms | 29.1 ms | median | 177 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-latency | 1.02 | 1.02 | 1.02 | median | 177 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-rate | 0.977 | 0.977 | 0.977 | median | 177 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>chain-wire-block | 143 kB | 143 kB | 143 kB | median | 177 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>finality | 228 ms | 228 ms | 228 ms | median | 177 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms2-group-table"></a>finality-p99 | 229 ms | 229 ms | 229 ms | median | 177 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, slow-ms = 5, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>block-rate | 5.74 | 5.74 | 5.74 | median | 174 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes | 0.992 | 0.992 | 0.992 | median | 174 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block | 131 kB | 131 kB | 131 kB | median | 174 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 97.8 kB | 97.8 kB | median | 174 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-certificates | 16.7 kB | 16.7 kB | 16.7 kB | median | 174 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 174 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-cpu | 1.41 | 1.41 | 1.41 | median | 174 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-cpu-block | 35.2 ms | 35.2 ms | 35.2 ms | median | 174 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-latency | 1.04 | 1.04 | 1.04 | median | 174 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-rate | 0.944 | 0.944 | 0.944 | median | 174 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>chain-wire-block | 141 kB | 141 kB | 141 kB | median | 174 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>finality | 234 ms | 234 ms | 234 ms | median | 174 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-slow-ms5-group-table"></a>finality-p99 | 235 ms | 235 ms | 235 ms | median | 174 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.08 | 6.08 | 6.08 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 132 kB | 132 kB | 132 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 98.8 kB | 98.8 kB | 98.8 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.7 kB | 16.7 kB | 16.7 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 24.9 ms | 24.9 ms | 24.9 ms | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 143 kB | 142 kB | 143 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 225 ms | 225 ms | 225 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 225 ms | 225 ms | 225 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 56 | 56 | 56 | median | 0 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = late, clock = table, warm-ms = 60000, span-ms = 40000, group = late

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>block-rate | 6.08 | 6.08 | 6.09 | median | 730 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0 | median | 730 |
| <a id="join-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 363 | 363 | 363 | median | 730 |
| <a id="join-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 42.4 MB | 42.2 MB | 42.8 MB | median | 730 |
| <a id="join-bytes-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 39.4 MB | 39.2 MB | 40 MB | median | 730 |
| <a id="join-time-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>join-time | 4.66 s | 4.51 s | 5.39 s | median | 730 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-late-clock-table-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 165 ms | 165 ms | 165 ms | median | 730 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.22 | 1.15 | 1.28 | median | 301 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 190 kB | 188 kB | 190 kB | median | 301 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 148 kB | 147 kB | 148 kB | median | 301 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 20.5 kB | 20.4 kB | 20.9 kB | median | 301 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 20.7 kB | 20.5 kB | 21 kB | median | 301 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 32.6 ms | 32.1 ms | 33.2 ms | median | 301 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 203 kB | 201 kB | 204 kB | median | 301 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 62 | 57.5 | 66.5 | median | 301 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 225 ms | 225 ms | 225 ms | median | 301 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 225 ms | 225 ms | 225 ms | median | 301 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 5.47 s | 4.94 s | 6 s | median | 301 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.37 | 5.3 | 5.38 | median | 480 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 153 kB | 153 kB | 155 kB | median | 480 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 32.8 kB | 32.5 kB | 32.9 kB | median | 480 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 89.7 kB | 89.2 kB | 91.8 kB | median | 480 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 16.7 kB | 16.7 kB | 16.7 kB | median | 480 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 13.7 kB | 13.7 kB | 13.8 kB | median | 480 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 20.3 ms | 20.1 ms | 20.4 ms | median | 480 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 162 kB | 162 kB | 164 kB | median | 480 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 480 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 260 ms | 260 ms | 260 ms | median | 480 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 363 ms | 363 ms | 364 ms | median | 480 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 328 ms | 327 ms | 328 ms | median | 480 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-row, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 5.25 | 5.22 | 5.28 | median | 315 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 125 kB | 125 kB | 126 kB | median | 315 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 96.8 kB | 97.8 kB | median | 315 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 13.8 kB | 13.8 kB | 13.9 kB | median | 315 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 14 kB | 14 kB | 14.1 kB | median | 315 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 30.9 ms | 30.8 ms | 31.2 ms | median | 315 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 134 kB | 134 kB | 134 kB | median | 315 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 65 | 64.5 | 68 | median | 315 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 209 ms | 209 ms | 209 ms | median | 315 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 209 ms | 209 ms | 209 ms | median | 315 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-row-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 463 ms | 432 ms | 494 ms | median | 315 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = silent-spread, clock = table, warm-ms = 8000, span-ms = 20000, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>block-rate | 5.45 | 5.4 | 5.53 | median | 328 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 125 kB | 125 kB | 125 kB | median | 328 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.8 kB | 97.3 kB | 98.2 kB | median | 328 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 13.4 kB | 13.2 kB | 13.5 kB | median | 328 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 13.5 kB | 13.3 kB | 13.6 kB | median | 328 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 29.8 ms | 29.3 ms | 30.2 ms | median | 328 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 133 kB | 133 kB | 133 kB | median | 328 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>empty-views | 58 | 54 | 61.5 | median | 328 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality | 209 ms | 209 ms | 209 ms | median | 328 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 209 ms | 209 ms | 209 ms | median | 328 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-silent-spread-clock-table-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 463 ms | 426 ms | 463 ms | median | 328 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, warm-ms = 8000, span-ms = 30000, group = stress

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 4.27 | 4.23 | 4.33 | median | 386 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 188 kB | 188 kB | 188 kB | median | 386 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 147 kB | 147 kB | median | 386 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 20.4 kB | 20.4 kB | 20.5 kB | median | 386 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 20.6 kB | 20.5 kB | 20.6 kB | median | 386 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 31 ms | 30.9 ms | 31.2 ms | median | 386 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 201 kB | 201 kB | 201 kB | median | 386 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 76 | 73.5 | 76.5 | median | 386 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality | 227 ms | 227 ms | 227 ms | median | 386 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 227 ms | 227 ms | 227 ms | median | 386 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 1.29 s | 1.26 s | 1.79 s | median | 386 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = off, fault = calm, clock = table, group = table

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 6.1 | 6.1 | 6.1 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 132 kB | 132 kB | 132 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 98.6 kB | 98.6 kB | 98.6 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 16.8 kB | 16.8 kB | 16.8 kB | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 24.8 ms | 24.8 ms | 24.8 ms | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 142 kB | 142 kB | 142 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>finality | 224 ms | 224 ms | 224 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 225 ms | 225 ms | 225 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 27](#run-27)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 6.06 | 6.06 | 6.06 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 131 kB | 131 kB | 131 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 97.6 kB | 97.5 kB | 97.6 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 16.7 kB | 16.7 kB | 16.7 kB | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 26.1 ms | 25.9 ms | 26.1 ms | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 141 kB | 141 kB | 141 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 226 ms | 226 ms | 226 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 227 ms | 226 ms | 227 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = timed

[Run 28](#run-28)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>block-rate | 6.07 | 6.07 | 6.07 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block | 131 kB | 131 kB | 131 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 97.5 kB | 97.5 kB | 97.5 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 16.6 kB | 16.6 kB | 16.6 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 16.7 kB | 16.7 kB | 16.7 kB | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-cpu-block | 25.5 ms | 25.4 ms | 25.5 ms | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>chain-wire-block | 141 kB | 141 kB | 141 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality | 226 ms | 226 ms | 226 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-timed"></a>finality-p99 | 226 ms | 226 ms | 226 ms | median | 183 |

<a id="t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 80000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = flood, clock = table, warm-ms = 8000, span-ms = 60000, group = stress

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 6.05 | 5.99 | 6.08 | median | 1085 |
| <a id="chain-bytes-block-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 113 kB | 113 kB | 113 kB | median | 1085 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 79.3 kB | 79.1 kB | 79.4 kB | median | 1085 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 16.9 kB | 16.9 kB | 16.9 kB | median | 1085 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 17 kB | 17 kB | 17 kB | median | 1085 |
| <a id="chain-cpu-block-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 24.6 ms | 24.6 ms | 24.6 ms | median | 1085 |
| <a id="chain-wire-block-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 123 kB | 123 kB | 124 kB | median | 1085 |
| <a id="empty-views-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 4 | 3.5 | 4.5 | median | 1085 |
| <a id="finality-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality | 214 ms | 214 ms | 214 ms | median | 1085 |
| <a id="finality-p99-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 359 ms | 359 ms | 359 ms | median | 1085 |
| <a id="longest-gap-t43-n64-f21-block80000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-flood-clock-table-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 1.21 s | 1.21 s | 1.74 s | median | 1085 |

<a id="t43-n64-f21-group-costs"></a>

## t = 43, n = 64, f = 21, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t43-n64-f21-group-costs"></a>cost-assemble | 3.14 ms | 3.14 ms | 3.14 ms | median | 1 |
| <a id="cost-check-t43-n64-f21-group-costs"></a>cost-check | 1.26 ms | 1.26 ms | 1.26 ms | median | 1 |
| <a id="cost-form-t43-n64-f21-group-costs"></a>cost-form | 4.24 ms | 4.24 ms | 4.24 ms | median | 1 |
| <a id="cost-form-vote-t43-n64-f21-group-costs"></a>cost-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-hash-t43-n64-f21-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t43-n64-f21-group-costs"></a>cost-later-check | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-later-form-t43-n64-f21-group-costs"></a>cost-later-form | 4.25 ms | 4.25 ms | 4.25 ms | median | 1 |
| <a id="cost-later-form-vote-t43-n64-f21-group-costs"></a>cost-later-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-sign-t43-n64-f21-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t43-n64-f21-group-costs"></a>cost-single | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-vote-t43-n64-f21-group-costs"></a>cost-vote | 254 µs | 254 µs | 254 µs | median | 1 |
| <a id="cost-votes-t43-n64-f21-group-costs"></a>cost-votes | 2.09 ms | 2.09 ms | 2.09 ms | median | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 7.68 | 7.68 | 7.68 | median | 231 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 53.3 kB | 53.3 kB | 53.3 kB | median | 231 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 231 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 26 kB | 26 kB | 26 kB | median | 231 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 26.2 kB | 26.2 kB | 26.2 kB | median | 231 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 35.3 ms | 35.3 ms | 35.3 ms | median | 231 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 69.3 kB | 69.3 kB | 69.3 kB | median | 231 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 195 ms | 195 ms | 195 ms | median | 231 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 195 ms | 195 ms | 195 ms | median | 231 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 7.63 | 7.63 | 7.63 | median | 228 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 53.4 kB | 53.4 kB | 53.4 kB | median | 228 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.1 kB | 1.09 kB | 1.1 kB | median | 228 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 26 kB | 26 kB | 26 kB | median | 228 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 26.2 kB | 26.2 kB | 26.2 kB | median | 228 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 36.6 ms | 36.6 ms | 36.6 ms | median | 228 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 69.3 kB | 69.3 kB | 69.3 kB | median | 228 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 196 ms | 196 ms | 196 ms | median | 228 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 228 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>block-rate | 5.02 | 5.02 | 5.02 | median | 150 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block | 151 kB | 151 kB | 151 kB | median | 150 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-blocks | 98.7 kB | 98.7 kB | 98.7 kB | median | 150 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-certificates | 26 kB | 26 kB | 26 kB | median | 150 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-bytes-block-votes | 26.2 kB | 26.2 kB | 26.2 kB | median | 150 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-cpu-block | 36 ms | 36 ms | 36 ms | median | 150 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>chain-wire-block | 167 kB | 167 kB | 167 kB | median | 150 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality | 264 ms | 264 ms | 264 ms | median | 150 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-group-table"></a>finality-p99 | 264 ms | 264 ms | 264 ms | median | 150 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, warm-ms = 4000, group = locked

[Run 31](#run-31)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>block-rate | 5.01 | 5.01 | 5.01 | median | 150 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block | 151 kB | 151 kB | 151 kB | median | 150 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 98.9 kB | 98.9 kB | 98.9 kB | median | 150 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 26.1 kB | 26.1 kB | 26.1 kB | median | 150 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 26.3 kB | 26.3 kB | 26.3 kB | median | 150 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-cpu-block | 36.9 ms | 36.9 ms | 36.9 ms | median | 150 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>chain-wire-block | 167 kB | 167 kB | 167 kB | median | 150 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality | 265 ms | 265 ms | 265 ms | median | 150 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-warm-ms4000-group-locked"></a>finality-p99 | 266 ms | 266 ms | 266 ms | median | 150 |

<a id="t67-n100-f33-group-costs"></a>

## t = 67, n = 100, f = 33, group = costs

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t67-n100-f33-group-costs"></a>cost-assemble | 4.31 ms | 4.31 ms | 4.31 ms | median | 1 |
| <a id="cost-check-t67-n100-f33-group-costs"></a>cost-check | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-form-t67-n100-f33-group-costs"></a>cost-form | 5.46 ms | 5.46 ms | 5.46 ms | median | 1 |
| <a id="cost-form-vote-t67-n100-f33-group-costs"></a>cost-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-hash-t67-n100-f33-group-costs"></a>cost-hash | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-later-check-t67-n100-f33-group-costs"></a>cost-later-check | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |
| <a id="cost-later-form-t67-n100-f33-group-costs"></a>cost-later-form | 5.44 ms | 5.44 ms | 5.44 ms | median | 1 |
| <a id="cost-later-form-vote-t67-n100-f33-group-costs"></a>cost-later-form-vote | 128 µs | 128 µs | 128 µs | median | 1 |
| <a id="cost-sign-t67-n100-f33-group-costs"></a>cost-sign | 306 µs | 306 µs | 306 µs | median | 1 |
| <a id="cost-single-t67-n100-f33-group-costs"></a>cost-single | 1.25 ms | 1.25 ms | 1.25 ms | median | 1 |
| <a id="cost-vote-t67-n100-f33-group-costs"></a>cost-vote | 240 µs | 240 µs | 240 µs | median | 1 |
| <a id="cost-votes-t67-n100-f33-group-costs"></a>cost-votes | 2.09 ms | 2.09 ms | 2.09 ms | median | 1 |
