# Measured costs: list of T signatures

Each party signs separately under its own ML-DSA-65 key. See the [page](../../ideas/chain/vote-lists.md), [specification](../../specs/simplex-lists.md), [chain-scheme](../../commonware/scheme), [yardsticks](../../code/yardsticks), [chain-sim](../../commonware/sim), [chain-seeded](../../commonware/seeded), [aggregate-list](../../code/aggregate/list).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

Words in the settings: *signs*: the library that signs, where it is not the one that checks; *vector*: the check on vector kernels in code/aggregate/list, built for the processor as the aggregates are; *messages*: one for all signers, or one for each.

Costs of this design: *store-key*: one expanded key; *cpu-sign-vote*: two signatures and the signer's own check, on its key as the other rows hold it; *verify-time-known*: the check of a list whose votes were each checked before, which reads no key; *cpu-parse-key*: parsing a key, where the library expands it at each check.

This page has parts: [1](list-certificate.md), 2.

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh chain-scheme` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `1c7a04e568df` |  |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 3-of-4 7-of-10 17-of-25 25-of-37` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-3 bash code/bench.sh chain-seeded` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `a07d1bf9d660` (changed since) |  |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh chain-sim group=late 17-of-25 25-of-37` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 17-of-25 25-of-37` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-16"></a>16 | `taskset -c 0 bash code/bench.sh aggregate-list` | measured, 1 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `19fa8d898cd8` |  |
| <a id="run-17"></a>17 | `taskset -c 0-15 bash code/bench.sh chain-sim group=loss 25-of-37` | measured, 16 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-18"></a>18 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 25-of-37` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-19"></a>19 | `taskset -c 0-79 bash code/bench.sh chain-sim group=real 25-of-37` | measured, 80 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-20"></a>20 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 25-of-37` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-21"></a>21 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 25-of-37` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-22"></a>22 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 34-of-50` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-23"></a>23 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 34-of-50` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-24"></a>24 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 34-of-50` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-25"></a>25 | `taskset -c 0-7 bash code/bench.sh chain-sim group=loss 43-of-64` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-26"></a>26 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=1000` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-27"></a>27 | `taskset -c 0-3 bash code/bench.sh chain-sim group=late 43-of-64` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-28"></a>28 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 43-of-64` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-29"></a>29 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 43-of-64 block=100000` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-30"></a>30 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 43-of-64` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-31"></a>31 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 43-of-64` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-32"></a>32 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 43-of-64` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-33"></a>33 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=list-certificate` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-34"></a>34 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 67-of-100 only=list-certificate+` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-35"></a>35 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 67-of-100` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-36"></a>36 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 67-of-100` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-37"></a>37 | `taskset -c 0-3 bash code/bench.sh yardsticks 67-of-100` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `3d415c4da0ff` |  |
| <a id="run-38"></a>38 | `taskset -c 0-3 bash code/bench.sh yardsticks 171-of-256 683-of-1024 4032-of-4032` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `3d415c4da0ff` |  |
| <a id="run-39"></a>39 | `taskset -c 0-3 bash code/bench.sh yardsticks 10923-of-16128` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `3d415c4da0ff` |  |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 2.37 | 2.35 | 2.38 | median | 425 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 303 | 303 | 304 | median | 425 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 6.2 MB | 6.19 MB | 6.21 MB | median | 425 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 11.6 kB | 11.3 kB | 11.7 kB | median | 425 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.12 kB | median | 425 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 5.97 MB | 5.96 MB | 5.98 MB | median | 425 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 217 kB | 217 kB | 218 kB | median | 425 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.809 | 0.808 | 0.81 | median | 425 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 13.2 ms | 13.2 ms | 13.2 ms | median | 425 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 3.6 | 3.6 | 3.6 | median | 425 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.272 | 0.27 | 0.274 | median | 425 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 6.2 MB | 6.2 MB | 6.21 MB | median | 425 |
| <a id="empty-views-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 1 | 0.5 | 1 | median | 425 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 619 ms | 618 ms | 619 ms | median | 425 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 1.48 s | 1.47 s | 1.52 s | median | 425 |
| <a id="longest-gap-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 1.4 s | 1.38 s | 1.48 s | median | 425 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 9.38 | 9.35 | 9.43 | median | 1690 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12.2 | 12.2 | 12.2 | median | 1690 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 250 kB | 250 kB | 250 kB | median | 1690 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 0 B | 0 B | 10.2 B | median | 1690 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 1690 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 6.79 kB | 6.79 kB | 6.79 kB | median | 1690 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 1690 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.443 | 0.442 | 0.443 | median | 1690 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 7.22 ms | 7.22 ms | 7.22 ms | median | 1690 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 0.905 | 0.905 | 0.905 | median | 1690 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 1.08 | 1.08 | 1.08 | median | 1690 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 256 kB | 256 kB | 256 kB | median | 1690 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 156 ms | 156 ms | 156 ms | median | 1690 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 196 ms | 193 ms | 197 ms | median | 1690 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.439 | 0.39 | 0.449 | median | 73 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 443 | 438 | 504 | median | 73 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 9.04 MB | 8.94 MB | 10.3 MB | median | 73 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 3.63 kB | 3.37 kB | 3.92 kB | median | 73 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.73 kB | 1.67 kB | 1.93 kB | median | 73 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 8.67 MB | 8.57 MB | 9.86 MB | median | 73 |
| <a id="chain-bytes-block-resolver-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-resolver | 0 B | 0 B | 40.6 B | median | 73 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 365 kB | 359 kB | 414 kB | median | 73 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 1.18 | 1.17 | 1.33 | median | 73 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 19.3 ms | 19.1 ms | 21.7 ms | median | 73 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 12.8 | 12.5 | 12.9 | median | 73 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.0564 | 0.0504 | 0.0572 | median | 73 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 9.05 MB | 8.95 MB | 10.3 MB | median | 73 |
| <a id="empty-views-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 14 | 13.5 | 16.5 | median | 73 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 2.24 s | 2.21 s | 2.27 s | median | 73 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 6.14 s | 5.65 s | 7.99 s | median | 73 |
| <a id="longest-gap-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 8.51 s | 6.79 s | 10.4 s | median | 73 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 5.6 | 5.54 | 5.61 | median | 1002 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12.3 | 12.3 | 12.3 | median | 1002 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 250 kB | 250 kB | 250 kB | median | 1002 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 62.6 B | 61.9 B | 65.4 B | median | 1002 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.12 kB | median | 1002 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 7.09 kB | 7.08 kB | 7.12 kB | median | 1002 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 1002 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.447 | 0.446 | 0.447 | median | 1002 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 7.29 ms | 7.29 ms | 7.3 ms | median | 1002 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 1.4 | 1.4 | 1.41 | median | 1002 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.716 | 0.713 | 0.718 | median | 1002 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 256 kB | 256 kB | 256 kB | median | 1002 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 248 ms | 248 ms | 249 ms | median | 1002 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 288 ms | 288 ms | 289 ms | median | 1002 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 6.57 | 6.57 | 6.57 | median | 396 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 303 | 303 | 303 | median | 396 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 6.21 MB | 6.21 MB | 6.21 MB | median | 396 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 396 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 5.97 MB | 5.97 MB | 5.97 MB | median | 396 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 396 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 0.787 | 0.787 | 0.787 | median | 396 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 12.9 ms | 12.9 ms | 12.9 ms | median | 396 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 1.33 | 1.33 | 1.33 | median | 396 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 0.753 | 0.753 | 0.753 | median | 396 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 6.22 MB | 6.22 MB | 6.22 MB | median | 396 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 228 ms | 228 ms | 228 ms | median | 396 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 229 ms | 229 ms | 229 ms | median | 396 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 9.58 | 9.58 | 9.58 | median | 574 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 12.2 | 12.2 | 12.2 | median | 574 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 250 kB | 250 kB | 250 kB | median | 574 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 574 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 6.77 kB | 6.76 kB | 6.77 kB | median | 574 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 574 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 0.44 | 0.44 | 0.441 | median | 574 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 7.19 ms | 7.18 ms | 7.19 ms | median | 574 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 0.904 | 0.904 | 0.904 | median | 574 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 1.1 | 1.1 | 1.1 | median | 574 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 256 kB | 256 kB | 256 kB | median | 574 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 155 ms | 155 ms | 155 ms | median | 574 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 574 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 6.57 | 6.57 | 6.57 | median | 198 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 307 | 307 | 307 | median | 198 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 6.19 MB | 6.19 MB | 6.19 MB | median | 198 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 198 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 5.94 MB | 5.94 MB | 5.94 MB | median | 198 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 241 kB | 241 kB | 241 kB | median | 198 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.774 | 0.774 | 0.775 | median | 198 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 12.6 ms | 12.6 ms | 12.6 ms | median | 198 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.33 | 1.33 | 1.33 | median | 198 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.753 | 0.753 | 0.754 | median | 198 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 6.19 MB | 6.19 MB | 6.19 MB | median | 198 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 228 ms | 228 ms | 228 ms | median | 198 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 229 ms | 229 ms | 229 ms | median | 198 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.58 | 9.58 | 9.58 | median | 287 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 12.4 | 12.4 | 12.4 | median | 287 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 250 kB | 250 kB | 250 kB | median | 287 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 287 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 6.64 kB | 6.62 kB | 6.64 kB | median | 287 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 242 kB | 242 kB | 243 kB | median | 287 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.416 | 0.415 | 0.416 | median | 287 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 6.77 ms | 6.76 ms | 6.78 ms | median | 287 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.904 | 0.904 | 0.904 | median | 287 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.1 | 1.1 | 1.1 | median | 287 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 256 kB | 255 kB | 256 kB | median | 287 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 155 ms | 155 ms | 155 ms | median | 287 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 287 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 9.57 | 9.34 | 9.57 | median | 1130 |
| <a id="empty-views-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 1 | 1 | 1 | median | 1130 |
| <a id="join-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 566 | 566 | 566 | median | 1130 |
| <a id="join-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 66.5 MB | 62.8 MB | 66.6 MB | median | 1130 |
| <a id="join-bytes-backfill-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 45.9 MB | 45.7 MB | 45.9 MB | median | 1130 |
| <a id="join-time-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 6.44 s | 6.35 s | 6.52 s | median | 1130 |
| <a id="longest-gap-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 158 ms | 157 ms | 1.16 s | median | 1130 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.55 | 9.54 | 9.55 | median | 288 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 12.4 | 12.4 | 12.4 | median | 288 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 250 kB | 249 kB | 250 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.63 kB | 6.63 kB | 6.64 kB | median | 288 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 288 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.431 | 0.431 | 0.432 | median | 288 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 7.09 ms | 7.04 ms | 7.11 ms | median | 288 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.906 | 0.906 | 0.906 | median | 288 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.1 | 1.1 | 1.1 | median | 288 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 255 kB | 255 kB | 256 kB | median | 288 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 156 ms | 156 ms | 156 ms | median | 288 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 288 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 6.3 | 6.3 | 6.31 | median | 189 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 54 | 54 | 54 | median | 189 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 6.3 MB | 6.29 MB | 6.3 MB | median | 189 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 97.4 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 5.96 MB | 5.96 MB | 5.96 MB | median | 189 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 189 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 1.1 | 1.09 | 1.1 | median | 189 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 21.4 ms | 21.4 ms | 21.4 ms | median | 189 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 1.18 | 1.18 | 1.18 | median | 189 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 0.888 | 0.888 | 0.888 | median | 189 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 6.3 MB | 6.3 MB | 6.3 MB | median | 189 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality | 235 ms | 235 ms | 235 ms | median | 189 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 241 ms | 241 ms | 242 ms | median | 189 |
| <a id="link-lateness-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 19.4 µs | 18.7 µs | 22.5 µs | median | 189 |
| <a id="pinned-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 189 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 19](#run-19)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 7.3 | 7.3 | 7.31 | median | 219 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 2.97 | 2.97 | 2.98 | median | 219 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 346 kB | 346 kB | 347 kB | median | 219 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 98 kB | median | 219 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 6.62 kB | 6.62 kB | 6.64 kB | median | 219 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 242 kB | 242 kB | 243 kB | median | 219 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.533 | 0.528 | 0.537 | median | 219 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 10.4 ms | 10.4 ms | 10.4 ms | median | 219 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.949 | 0.948 | 0.949 | median | 219 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 219 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 352 kB | 352 kB | 353 kB | median | 219 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 188 ms | 188 ms | 188 ms | median | 219 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 192 ms | 192 ms | 192 ms | median | 219 |
| <a id="link-lateness-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 34.5 µs | 33.8 µs | 42.1 µs | median | 219 |
| <a id="pinned-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 219 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 2.04 | 2.03 | 2.05 | median | 368 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 52.7 | 52.7 | 53 | median | 368 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 6.36 MB | 6.35 MB | 6.37 MB | median | 368 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 25.2 kB | 24.8 kB | 25.4 kB | median | 368 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 97.8 kB | 97.7 kB | 98.3 kB | median | 368 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 6.01 MB | 6 MB | 6.02 MB | median | 368 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 227 kB | 227 kB | 228 kB | median | 368 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.823 | 0.821 | 0.825 | median | 368 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 13.7 ms | 13.7 ms | 13.7 ms | median | 368 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 2.38 | 2.38 | 2.38 | median | 368 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.403 | 0.401 | 0.405 | median | 368 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 6.37 MB | 6.36 MB | 6.38 MB | median | 368 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 1 | 1 | 1 | median | 368 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 635 ms | 634 ms | 637 ms | median | 368 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 1.42 s | 1.36 s | 1.46 s | median | 368 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 2.42 s | 1.94 s | 2.51 s | median | 368 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 4.59 | 4.56 | 4.61 | median | 824 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 2.87 | 2.86 | 2.88 | median | 824 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 345 kB | 345 kB | 345 kB | median | 824 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 5.96 kB | 5.66 kB | 6.13 kB | median | 824 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 97.5 kB | 97.4 kB | 97.6 kB | median | 824 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 7.41 kB | 7.38 kB | 7.41 kB | median | 824 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 234 kB | 234 kB | 234 kB | median | 824 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.454 | 0.454 | 0.454 | median | 824 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 7.55 ms | 7.54 ms | 7.55 ms | median | 824 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 0.977 | 0.977 | 0.978 | median | 824 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.906 | 0.899 | 0.909 | median | 824 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 350 kB | 350 kB | 351 kB | median | 824 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 261 ms | 261 ms | 261 ms | median | 824 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 462 ms | 453 ms | 467 ms | median | 824 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0 | 0 | 0.00833 | median | 1 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 39 | 38 | 39.5 | median | 1 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 60 s | 53.7 s | 60 s | median | 1 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 38 | 36 | 38 | median | 0 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 6.31 | 6.3 | 6.31 | median | 378 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes | 54.1 | 54 | 54.2 | median | 378 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 6.32 MB | 6.31 MB | 6.32 MB | median | 378 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 98.1 kB | 97.7 kB | 98.1 kB | median | 378 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 5.98 MB | 5.97 MB | 5.98 MB | median | 378 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 243 kB | 243 kB | 243 kB | median | 378 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu | 0.808 | 0.807 | 0.809 | median | 378 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 13.4 ms | 13.4 ms | 13.4 ms | median | 378 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-latency | 1.2 | 1.2 | 1.2 | median | 378 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-rate | 0.872 | 0.872 | 0.872 | median | 378 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 6.32 MB | 6.31 MB | 6.33 MB | median | 378 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 234 ms | 234 ms | 234 ms | median | 378 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 235 ms | 235 ms | 235 ms | median | 378 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 447 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes | 2.98 | 2.97 | 2.98 | median | 447 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 346 kB | 346 kB | 347 kB | median | 447 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 97.5 kB | 97.5 kB | 97.5 kB | median | 447 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 6.77 kB | 6.77 kB | 6.77 kB | median | 447 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 447 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu | 0.453 | 0.453 | 0.453 | median | 447 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 7.54 ms | 7.54 ms | 7.54 ms | median | 447 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-latency | 0.947 | 0.947 | 0.947 | median | 447 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 447 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 352 kB | 352 kB | 352 kB | median | 447 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 185 ms | 185 ms | 185 ms | median | 447 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 186 ms | 186 ms | 186 ms | median | 447 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 6.31 | 6.31 | 6.31 | median | 189 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 54.2 | 54.2 | 54.3 | median | 189 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 6.29 MB | 6.29 MB | 6.29 MB | median | 189 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 97.3 kB | 97.3 kB | 97.3 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 5.95 MB | 5.95 MB | 5.96 MB | median | 189 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 189 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.787 | 0.786 | 0.787 | median | 189 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 13.1 ms | 13.1 ms | 13.1 ms | median | 189 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.2 | 1.2 | 1.2 | median | 189 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.872 | 0.872 | 0.872 | median | 189 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 6.3 MB | 6.3 MB | 6.3 MB | median | 189 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 234 ms | 234 ms | 234 ms | median | 189 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 235 ms | 235 ms | 235 ms | median | 189 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 225 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 2.98 | 2.98 | 2.98 | median | 225 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 346 kB | 346 kB | 346 kB | median | 225 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 96.8 kB | 96.8 kB | 96.8 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 6.63 kB | 6.63 kB | 6.63 kB | median | 225 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 225 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.426 | 0.426 | 0.426 | median | 225 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 7.11 ms | 7.1 ms | 7.11 ms | median | 225 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.947 | 0.947 | 0.947 | median | 225 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 225 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 351 kB | 351 kB | 351 kB | median | 225 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 185 ms | 185 ms | 185 ms | median | 225 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 186 ms | 186 ms | 186 ms | median | 225 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 7.42 | 7.41 | 7.44 | median | 891 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0 | median | 891 |
| <a id="join-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 444 | 444 | 444 | median | 891 |
| <a id="join-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 101 MB | 99.6 MB | 101 MB | median | 891 |
| <a id="join-bytes-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 83.4 MB | 83.1 MB | 83.8 MB | median | 891 |
| <a id="join-time-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.28 s | 5.13 s | 5.4 s | median | 891 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 359 ms | 264 ms | 359 ms | median | 891 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.51 | 1.51 | 1.51 | median | 300 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 47 | 46.8 | 47.3 | median | 300 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 7.83 MB | 7.83 MB | 7.83 MB | median | 300 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 300 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 7.39 MB | 7.39 MB | 7.39 MB | median | 300 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 299 kB | 299 kB | 299 kB | median | 300 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.79 | 0.767 | 0.808 | median | 300 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 16.3 ms | 16.3 ms | 16.3 ms | median | 300 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 1.2 | 1.2 | 1.2 | median | 300 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.958 | 0.876 | 1.08 | median | 300 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 7.84 MB | 7.84 MB | 7.84 MB | median | 300 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 300 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 234 ms | 234 ms | 234 ms | median | 300 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 235 ms | 235 ms | 235 ms | median | 300 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 12.8 s | 12.8 s | 12.8 s | median | 300 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.57 | 1.57 | 1.57 | median | 300 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 2.71 | 2.7 | 2.72 | median | 300 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 451 kB | 451 kB | 451 kB | median | 300 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 144 kB | 144 kB | 144 kB | median | 300 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 7.42 kB | 7.42 kB | 7.42 kB | median | 300 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 299 kB | 299 kB | 299 kB | median | 300 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.428 | 0.414 | 0.435 | median | 300 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 8.74 ms | 8.74 ms | 8.77 ms | median | 300 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.947 | 0.947 | 0.947 | median | 300 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.994 | 0.91 | 1.12 | median | 300 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 458 kB | 458 kB | 458 kB | median | 300 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 300 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 185 ms | 185 ms | 185 ms | median | 300 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 186 ms | 186 ms | 186 ms | median | 300 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 12.8 s | 12.8 s | 12.8 s | median | 300 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.97 | 5.97 | 5.97 | median | 537 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 43.6 | 43.1 | 44.4 | median | 537 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 6.3 MB | 6.3 MB | 6.31 MB | median | 537 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 45.4 kB | 44.3 kB | 45.4 kB | median | 537 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 95.9 kB | 95.9 kB | 95.9 kB | median | 537 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 5.96 MB | 5.96 MB | 5.96 MB | median | 537 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 204 kB | 203 kB | 204 kB | median | 537 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.793 | 0.781 | 0.81 | median | 537 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 11.4 ms | 11.3 ms | 11.4 ms | median | 537 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.2 | 1.09 | 1.2 | median | 537 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.978 | 0.955 | 0.978 | median | 537 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 6.31 MB | 6.31 MB | 6.31 MB | median | 537 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 537 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 236 ms | 236 ms | 236 ms | median | 537 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 433 ms | 432 ms | 456 ms | median | 537 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 210 ms | 210 ms | 210 ms | median | 537 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.73 | 5.72 | 5.75 | median | 516 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 2.51 | 2.46 | 2.53 | median | 516 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 357 kB | 356 kB | 360 kB | median | 516 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 40.7 kB | 39.4 kB | 43.4 kB | median | 516 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 94.5 kB | 94.3 kB | 94.6 kB | median | 516 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 20.2 kB | 20 kB | 20.2 kB | median | 516 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 202 kB | 202 kB | 203 kB | median | 516 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.45 | 0.444 | 0.459 | median | 516 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 6.45 ms | 6.43 ms | 6.45 ms | median | 516 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.95 | 0.867 | 0.95 | median | 516 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.94 | 0.915 | 0.943 | median | 516 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 362 kB | 362 kB | 365 kB | median | 516 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 516 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 187 ms | 187 ms | 187 ms | median | 516 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 579 ms | 554 ms | 591 ms | median | 516 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 313 ms | 312 ms | 313 ms | median | 516 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.75 | 6.75 | 6.75 | median | 405 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 2.67 | 2.66 | 2.69 | median | 405 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 298 kB | 298 kB | 298 kB | median | 405 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 405 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.95 kB | 4.95 kB | 4.95 kB | median | 405 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 197 kB | 197 kB | 197 kB | median | 405 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.383 | 0.368 | 0.384 | median | 405 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 7.27 ms | 7.27 ms | 7.27 ms | median | 405 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.947 | 0.947 | 0.947 | median | 405 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.03 | 1.08 | median | 405 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 303 kB | 302 kB | 303 kB | median | 405 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 60 | 60 | 60 | median | 405 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 177 ms | 177 ms | 177 ms | median | 405 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 179 ms | 179 ms | 179 ms | median | 405 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 760 ms | 760 ms | 760 ms | median | 405 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.65 | 6.62 | 6.65 | median | 398 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 2.69 | 2.69 | 2.72 | median | 398 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 301 kB | 301 kB | 302 kB | median | 398 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 398 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.99 kB | 4.99 kB | 5 kB | median | 398 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 200 kB | 200 kB | 200 kB | median | 398 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.382 | 0.371 | 0.396 | median | 398 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 7.32 ms | 7.31 ms | 7.34 ms | median | 398 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.947 | 0.947 | 0.947 | median | 398 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.03 | 0.997 | 1.07 | median | 398 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 306 kB | 306 kB | 306 kB | median | 398 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 64 | 63.5 | 64 | median | 398 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 177 ms | 177 ms | 177 ms | median | 398 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 178 ms | 178 ms | 179 ms | median | 398 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 180 ms | 180 ms | 180 ms | median | 398 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 4.43 | 4.43 | 4.45 | median | 400 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 46.4 | 46.4 | 46.5 | median | 400 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 7.77 MB | 7.75 MB | 7.77 MB | median | 400 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 145 kB | 145 kB | 145 kB | median | 400 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 7.33 MB | 7.31 MB | 7.33 MB | median | 400 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 298 kB | 296 kB | 298 kB | median | 400 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.713 | 0.691 | 0.716 | median | 400 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 14 ms | 13.9 ms | 14 ms | median | 400 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.2 | 1.2 | 1.2 | median | 400 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.882 | 0.862 | 0.89 | median | 400 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 7.78 MB | 7.76 MB | 7.78 MB | median | 400 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 60 | 60 | 60 | median | 400 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 237 ms | 237 ms | 237 ms | median | 400 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 238 ms | 238 ms | 238 ms | median | 400 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 4.99 s | 4.99 s | 4.99 s | median | 400 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.07 | 5.07 | 5.07 | median | 456 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 2.74 | 2.74 | 2.75 | median | 456 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 459 kB | 459 kB | 459 kB | median | 456 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 143 kB | 143 kB | 143 kB | median | 456 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 7.59 kB | 7.59 kB | 7.59 kB | median | 456 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 308 kB | 308 kB | 308 kB | median | 456 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.412 | 0.398 | 0.412 | median | 456 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 8.02 ms | 8.02 ms | 8.03 ms | median | 456 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.954 | 0.954 | 0.954 | median | 456 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1 | 0.981 | 1.01 | median | 456 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 466 kB | 466 kB | 466 kB | median | 456 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 83 | 83 | 83 | median | 456 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 188 ms | 188 ms | 188 ms | median | 456 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 190 ms | 189 ms | 190 ms | median | 456 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.77 s | 5.77 s | 5.77 s | median | 456 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 20](#run-20)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 7.43 | 7.42 | 7.43 | median | 222 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 2.96 | 2.96 | 2.98 | median | 222 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 345 kB | 345 kB | 346 kB | median | 222 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 97.2 kB | 97.1 kB | 97.8 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.61 kB | 6.61 kB | 6.62 kB | median | 222 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 241 kB | 241 kB | 242 kB | median | 222 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.464 | 0.464 | 0.467 | median | 222 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 7.87 ms | 7.87 ms | 7.92 ms | median | 222 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.949 | 0.948 | 0.949 | median | 222 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 222 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 351 kB | 351 kB | 352 kB | median | 222 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 186 ms | 186 ms | 186 ms | median | 222 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 187 ms | 187 ms | 188 ms | median | 222 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 21](#run-21)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 6.3 | 6.3 | 6.3 | median | 189 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 54.2 | 54.2 | 54.2 | median | 189 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 6.3 MB | 6.3 MB | 6.3 MB | median | 189 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 97.5 kB | 97.5 kB | 97.5 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 5.96 MB | 5.96 MB | 5.96 MB | median | 189 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 242 kB | 242 kB | 242 kB | median | 189 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.937 | 0.935 | 0.941 | median | 189 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 15.9 ms | 15.9 ms | 16 ms | median | 189 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 1.2 | 1.2 | 1.2 | median | 189 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 0.874 | 0.874 | 0.874 | median | 189 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 6.31 MB | 6.31 MB | 6.31 MB | median | 189 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 236 ms | 236 ms | 236 ms | median | 189 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 237 ms | 237 ms | 237 ms | median | 189 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 21](#run-21)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 7.43 | 7.43 | 7.43 | median | 222 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 2.97 | 2.97 | 2.98 | median | 222 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 346 kB | 346 kB | 347 kB | median | 222 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 97.1 kB | 97 kB | 97.7 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 6.64 kB | 6.64 kB | 6.64 kB | median | 222 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 242 kB | 242 kB | 243 kB | median | 222 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.469 | 0.468 | 0.47 | median | 222 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 7.94 ms | 7.93 ms | 7.95 ms | median | 222 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.949 | 0.949 | 0.949 | median | 222 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 222 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 352 kB | 351 kB | 353 kB | median | 222 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 186 ms | 186 ms | 186 ms | median | 222 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 222 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 20](#run-20)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 5.85 | 5.85 | 5.85 | median | 351 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.6 | 2.5 | 2.64 | median | 351 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 362 kB | 361 kB | 364 kB | median | 351 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 37.6 kB | 37.2 kB | 38.9 kB | median | 351 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 99.8 kB | 99.8 kB | 99.8 kB | median | 351 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 19 kB | 19 kB | 19 kB | median | 351 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 205 kB | 205 kB | 206 kB | median | 351 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.521 | 0.501 | 0.539 | median | 351 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 7.41 ms | 7.39 ms | 7.57 ms | median | 351 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.948 | 0.865 | 0.949 | median | 351 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 0.951 | 0.944 | 0.955 | median | 351 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 367 kB | 367 kB | 369 kB | median | 351 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 351 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 187 ms | 187 ms | 187 ms | median | 351 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 579 ms | 577 ms | 580 ms | median | 351 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 312 ms | 312 ms | 313 ms | median | 351 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 20](#run-20)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.7 | 6.7 | 6.7 | median | 402 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.67 | 2.66 | 2.69 | median | 402 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 298 kB | 298 kB | 298 kB | median | 402 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 402 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 4.96 kB | 4.96 kB | 4.96 kB | median | 402 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 197 kB | 197 kB | 197 kB | median | 402 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.407 | 0.397 | 0.41 | median | 402 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 7.93 ms | 7.89 ms | 8.03 ms | median | 402 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.948 | 0.948 | 0.948 | median | 402 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.03 | 1.08 | median | 402 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 303 kB | 303 kB | 303 kB | median | 402 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 60 | 60 | 60 | median | 402 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 178 ms | 178 ms | 178 ms | median | 402 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 181 ms | 181 ms | 181 ms | median | 402 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 764 ms | 763 ms | 765 ms | median | 402 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 20](#run-20)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.65 | 6.65 | 6.65 | median | 399 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.7 | 2.69 | 2.72 | median | 399 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 299 kB | 299 kB | 300 kB | median | 399 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 399 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 4.98 kB | 4.98 kB | 4.98 kB | median | 399 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 198 kB | 198 kB | 198 kB | median | 399 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.421 | 0.405 | 0.423 | median | 399 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 7.98 ms | 7.92 ms | 8.05 ms | median | 399 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.948 | 0.947 | 0.948 | median | 399 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.03 | 1 | 1.07 | median | 399 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 304 kB | 304 kB | 304 kB | median | 399 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 64 | 64 | 64 | median | 399 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 178 ms | 178 ms | 178 ms | median | 399 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 180 ms | 180 ms | 180 ms | median | 399 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 181 ms | 181 ms | 182 ms | median | 399 |

<a id="t25-n37-f12-group-costs"></a>

## t = 25, n = 37, f = 12, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t25-n37-f12-group-costs"></a>cost-assemble | 12.7 µs | 12.7 µs | 12.7 µs | median | 1 |
| <a id="cost-check-t25-n37-f12-group-costs"></a>cost-check | 43.8 µs | 43.8 µs | 43.8 µs | median | 1 |
| <a id="cost-form-t25-n37-f12-group-costs"></a>cost-form | 17.6 µs | 17.6 µs | 17.6 µs | median | 1 |
| <a id="cost-form-vote-t25-n37-f12-group-costs"></a>cost-form-vote | 2.21 µs | 2.21 µs | 2.21 µs | median | 1 |
| <a id="cost-hash-t25-n37-f12-group-costs"></a>cost-hash | 2.04 ms | 2.04 ms | 2.04 ms | median | 1 |
| <a id="cost-later-check-t25-n37-f12-group-costs"></a>cost-later-check | 43.7 µs | 43.7 µs | 43.7 µs | median | 1 |
| <a id="cost-later-form-t25-n37-f12-group-costs"></a>cost-later-form | 13.3 µs | 13.3 µs | 13.3 µs | median | 1 |
| <a id="cost-later-form-vote-t25-n37-f12-group-costs"></a>cost-later-form-vote | 2.35 µs | 2.35 µs | 2.35 µs | median | 1 |
| <a id="cost-sign-t25-n37-f12-group-costs"></a>cost-sign | 2.94 µs | 2.94 µs | 2.94 µs | median | 1 |
| <a id="cost-single-t25-n37-f12-group-costs"></a>cost-single | 2.95 µs | 2.95 µs | 2.95 µs | median | 1 |
| <a id="cost-vote-t25-n37-f12-group-costs"></a>cost-vote | 1.87 µs | 1.87 µs | 1.87 µs | median | 1 |
| <a id="cost-votes-t25-n37-f12-group-costs"></a>cost-votes | 1.61 µs | 1.61 µs | 1.61 µs | median | 1 |

<a id="t25-n37-f12-library-ml-dsa-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-ml-dsa-keys-cached-threads1"></a>verify-time | 2.66 ms | 2.66 ms | 2.67 ms | median | 62 |
| <a id="wall-form-notarization-t25-n37-f12-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 2.67 ms | 2.67 ms | 2.68 ms | median | 62 |

<a id="t25-n37-f12-library-ml-dsa-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-ml-dsa-keys-cached-threads4"></a>verify-time | 791 µs | 788 µs | 793 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 799 µs | 797 µs | 802 µs | median | 248 |

<a id="t25-n37-f12-library-ml-dsa-keys-cached"></a>

## t = 25, n = 37, f = 12, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 107 µs | 106 µs | 107 µs | median | 1984 |

<a id="t25-n37-f12-library-mldsa-keys-cached-threads1"></a>

## t = 25, n = 37, f = 12, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-mldsa-keys-cached-threads1"></a>verify-time | 734 µs | 733 µs | 735 µs | median | 248 |
| <a id="wall-form-notarization-t25-n37-f12-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 770 µs | 769 µs | 770 µs | median | 248 |

<a id="t25-n37-f12-library-mldsa-keys-cached-threads4"></a>

## t = 25, n = 37, f = 12, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-mldsa-keys-cached-threads4"></a>verify-time | 241 µs | 241 µs | 242 µs | median | 992 |
| <a id="wall-form-notarization-t25-n37-f12-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 254 µs | 252 µs | 255 µs | median | 992 |

<a id="t25-n37-f12-library-mldsa-keys-cached"></a>

## t = 25, n = 37, f = 12, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.6 µs | 29.6 µs | 29.6 µs | median | 7936 |

<a id="t25-n37-f12-variant-simplex-keys-cached"></a>

## t = 25, n = 37, f = 12, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t25-n37-f12-variant-simplex-keys-cached"></a>cpu-form-finalization | 811 µs | 805 µs | 832 µs | median | 31 |
| <a id="cpu-form-notarization-t25-n37-f12-variant-simplex-keys-cached"></a>cpu-form-notarization | 811 µs | 801 µs | 824 µs | median | 31 |
| <a id="cpu-view-t25-n37-f12-variant-simplex-keys-cached"></a>cpu-view | 2.76 ms | 2.71 ms | 2.89 ms | median | 31 |
| <a id="verify-time-t25-n37-f12-variant-simplex-keys-cached"></a>verify-time | 743 µs | 740 µs | 746 µs | median | 31 |

<a id="t25-n37-f12-library-aws-lc-keys-parsed-threads1"></a>

## t = 25, n = 37, f = 12, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-aws-lc-keys-parsed-threads1"></a>verify-time | 1.3 ms | 1.29 ms | 1.3 ms | median | 124 |
| <a id="wall-form-notarization-t25-n37-f12-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 1.31 ms | 1.31 ms | 1.31 ms | median | 124 |

<a id="t25-n37-f12-library-aws-lc-keys-parsed-threads4"></a>

## t = 25, n = 37, f = 12, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t25-n37-f12-library-aws-lc-keys-parsed-threads4"></a>verify-time | 401 µs | 400 µs | 402 µs | median | 496 |
| <a id="wall-form-notarization-t25-n37-f12-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 412 µs | 411 µs | 413 µs | median | 496 |

<a id="t25-n37-f12-library-aws-lc-keys-parsed"></a>

## t = 25, n = 37, f = 12, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t25-n37-f12-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52.2 µs | 52.1 µs | 52.2 µs | median | 3968 |

<a id="t25-n37-f12-library-aws-lc-signs-mldsa"></a>

## t = 25, n = 37, f = 12, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t25-n37-f12-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 578 µs | 479 µs | 780 µs | median | 248 |

<a id="t25-n37-f12-library-aws-lc"></a>

## t = 25, n = 37, f = 12, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-aws-lc"></a>cert-bytes | 82.7 kB | 82.7 kB | 82.7 kB | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-aws-lc"></a>cpu-assemble | 4.58 µs | 4.58 µs | 4.58 µs | median | 63488 |
| <a id="verify-time-known-t25-n37-f12-library-aws-lc"></a>verify-time-known | 10.9 µs | 10.9 µs | 10.9 µs | median | 15872 |
| <a id="vote-bytes-t25-n37-f12-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t25-n37-f12-library-ml-dsa"></a>

## t = 25, n = 37, f = 12, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-ml-dsa"></a>cert-bytes | 82.7 kB | 82.7 kB | 82.7 kB | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-ml-dsa"></a>cpu-assemble | 4.58 µs | 4.58 µs | 4.58 µs | median | 63488 |
| <a id="cpu-sign-vote-t25-n37-f12-library-ml-dsa"></a>cpu-sign-vote | 1.92 ms | 1.36 ms | 2.74 ms | median | 124 |
| <a id="verify-time-known-t25-n37-f12-library-ml-dsa"></a>verify-time-known | 10.8 µs | 10.8 µs | 10.8 µs | median | 15872 |
| <a id="vote-bytes-t25-n37-f12-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t25-n37-f12-library-mldsa"></a>

## t = 25, n = 37, f = 12, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-library-mldsa"></a>cert-bytes | 82.7 kB | 82.7 kB | 82.7 kB | mean | 1 |
| <a id="cpu-assemble-t25-n37-f12-library-mldsa"></a>cpu-assemble | 4.51 µs | 4.5 µs | 4.51 µs | median | 63488 |
| <a id="cpu-sign-vote-t25-n37-f12-library-mldsa"></a>cpu-sign-vote | 542 µs | 446 µs | 739 µs | median | 248 |
| <a id="verify-time-known-t25-n37-f12-library-mldsa"></a>verify-time-known | 10.7 µs | 10.7 µs | 10.8 µs | median | 15872 |
| <a id="vote-bytes-t25-n37-f12-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t25-n37-f12-variant-simplex"></a>

## t = 25, n = 37, f = 12, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t25-n37-f12-variant-simplex"></a>cert-bytes | 82.7 kB | 82.7 kB | 82.7 kB | mean | 1 |
| <a id="cpu-sign-vote-t25-n37-f12-variant-simplex"></a>cpu-sign-vote | 567 µs | 528 µs | 634 µs | median | 1550 |
| <a id="vote-bytes-t25-n37-f12-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.28 | 7.28 | 7.28 | median | 657 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 416 | 415 | 416 | median | 657 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 657 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 657 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 657 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 330 kB | 329 kB | 330 kB | median | 657 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 0.985 | 0.985 | 0.986 | median | 657 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 20.2 ms | 20.1 ms | 20.2 ms | median | 657 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 0.963 | 0.963 | 0.964 | median | 657 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 1.01 | 1 | 1.02 | median | 657 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 657 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 214 ms | 214 ms | 214 ms | median | 657 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 266 ms | 266 ms | 266 ms | median | 657 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.48 | 7.48 | 7.48 | median | 673 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 12.4 | 12.4 | 12.4 | median | 673 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 340 kB | 340 kB | 340 kB | median | 673 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 673 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 9.36 kB | 9.36 kB | 9.36 kB | median | 673 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 329 kB | 329 kB | 330 kB | median | 673 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 0.426 | 0.426 | 0.426 | median | 673 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 8.71 ms | 8.71 ms | 8.71 ms | median | 673 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 0.932 | 0.932 | 0.934 | median | 673 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 1.04 | 1.03 | 1.05 | median | 673 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 348 kB | 348 kB | 348 kB | median | 673 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 207 ms | 207 ms | 207 ms | median | 673 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 259 ms | 259 ms | 259 ms | median | 673 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 5.03 | 4.99 | 5.04 | median | 301 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 418 | 417 | 418 | median | 301 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 11.3 MB | 11.3 MB | 11.4 MB | median | 301 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 301 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 301 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 301 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.998 | 0.998 | 0.999 | median | 301 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 20.5 ms | 20.5 ms | 20.5 ms | median | 301 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.4 | 1.39 | 1.42 | median | 301 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.722 | 0.701 | 0.726 | median | 301 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 301 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 312 ms | 312 ms | 314 ms | median | 301 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 380 ms | 379 ms | 380 ms | median | 301 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 7.37 | 7.37 | 7.37 | median | 442 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 442 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 340 kB | 340 kB | 340 kB | median | 442 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 442 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.27 kB | 9.26 kB | 9.28 kB | median | 442 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 442 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.433 | 0.433 | 0.434 | median | 442 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 8.88 ms | 8.87 ms | 8.89 ms | median | 442 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.942 | 0.936 | 0.943 | median | 442 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.05 | 1.03 | 1.06 | median | 442 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 348 kB | 347 kB | 348 kB | median | 442 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 209 ms | 209 ms | 209 ms | median | 442 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 261 ms | 261 ms | 261 ms | median | 442 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 7.29 | 7.29 | 7.29 | median | 438 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 419 | 418 | 419 | median | 438 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 438 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.12 kB | median | 438 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 438 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 438 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.985 | 0.984 | 0.986 | median | 438 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 20.1 ms | 20.1 ms | 20.2 ms | median | 438 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.964 | 0.957 | 0.964 | median | 438 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.03 | 1.02 | 1.05 | median | 438 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 438 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 214 ms | 214 ms | 214 ms | median | 438 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 266 ms | 266 ms | 266 ms | median | 438 |

<a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 7.47 | 7.47 | 7.47 | median | 450 |
| <a id="chain-bytes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 450 |
| <a id="chain-bytes-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 341 kB | 341 kB | 341 kB | median | 450 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 450 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.28 kB | 9.28 kB | 9.28 kB | median | 450 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 330 kB | 330 kB | 330 kB | median | 450 |
| <a id="chain-cpu-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.426 | 0.426 | 0.426 | median | 450 |
| <a id="chain-cpu-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 8.71 ms | 8.71 ms | 8.72 ms | median | 450 |
| <a id="chain-latency-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.934 | 0.928 | 0.934 | median | 450 |
| <a id="chain-rate-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.06 | 1.04 | 1.07 | median | 450 |
| <a id="chain-wire-block-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 349 kB | 348 kB | 349 kB | median | 450 |
| <a id="finality-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 207 ms | 207 ms | 207 ms | median | 450 |
| <a id="finality-p99-t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 259 ms | 259 ms | 259 ms | median | 450 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, idle-from-ms = 90000, warm-ms = 150000, span-ms = 30000, group = stress

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>block-rate | 7.3 | 7.3 | 7.31 | median | 658 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes | 3.52 | 3.52 | 3.52 | median | 658 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 658 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 19.4 B | 19.4 B | 68 B | median | 658 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98.1 kB | 98 kB | 98.1 kB | median | 658 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 9.4 kB | 9.4 kB | 9.41 kB | median | 658 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 329 kB | 329 kB | 330 kB | median | 658 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-cpu | 0.44 | 0.44 | 0.441 | median | 658 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-cpu-block | 9.1 ms | 9.09 ms | 9.1 ms | median | 658 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-latency | 0.934 | 0.934 | 0.934 | median | 658 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-rate | 1.05 | 1.04 | 1.06 | median | 658 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>chain-wire-block | 445 kB | 445 kB | 445 kB | median | 658 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>finality | 210 ms | 210 ms | 210 ms | median | 658 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>finality-p99 | 262 ms | 262 ms | 262 ms | median | 658 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.11 | 7.11 | 7.11 | median | 640 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 78.4 | 78.1 | 78.9 | median | 640 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 640 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 59.9 B | 39.9 B | 89.8 B | median | 640 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98 kB | 98 kB | 98 kB | median | 640 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 640 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 640 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 1.06 | 1.05 | 1.06 | median | 640 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 20.6 ms | 20.6 ms | 20.6 ms | median | 640 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 0.361 | 0.36 | 0.362 | median | 640 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 3.75 | 3.72 | 3.76 | median | 640 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 640 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 218 ms | 218 ms | 218 ms | median | 640 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 270 ms | 270 ms | 270 ms | median | 640 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 22](#run-22)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 1.73 | 1.73 | 1.75 | median | 157 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 2.99 | 2.99 | 3 | median | 157 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 440 kB | 436 kB | 440 kB | median | 157 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 22.9 kB | 22.4 kB | 23.2 kB | median | 157 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98.2 kB | 97.5 kB | 98.6 kB | median | 157 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 11.5 kB | 11.4 kB | 11.5 kB | median | 157 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 306 kB | 303 kB | 308 kB | median | 157 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 0.468 | 0.467 | 0.471 | median | 157 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 9.18 ms | 9.12 ms | 9.19 ms | median | 157 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 0.984 | 0.982 | 0.988 | median | 157 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 0.913 | 0.909 | 0.917 | median | 157 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 448 kB | 444 kB | 448 kB | median | 157 |
| <a id="empty-views-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 157 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 597 ms | 594 ms | 598 ms | median | 157 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 1.01 s | 1.01 s | 1.02 s | median | 157 |
| <a id="longest-gap-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>longest-gap | 1.01 s | 1 s | 1.01 s | median | 157 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = ml-dsa, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>block-rate | 7 | 7 | 7 | median | 420 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes | 92.4 | 92.3 | 92.5 | median | 420 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 420 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.2 kB | 98.1 kB | 98.2 kB | median | 420 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 420 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-votes | 330 kB | 330 kB | 330 kB | median | 420 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-cpu | 1.4 | 1.4 | 1.41 | median | 420 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-cpu-block | 29 ms | 29 ms | 29 ms | median | 420 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-latency | 0.97 | 0.964 | 0.97 | median | 420 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-rate | 1.01 | 0.995 | 1.02 | median | 420 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-wire-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 420 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>finality | 218 ms | 218 ms | 218 ms | median | 420 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>finality-p99 | 271 ms | 271 ms | 271 ms | median | 420 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>block-rate | 7.12 | 7.12 | 7.12 | median | 428 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes | 3.52 | 3.51 | 3.52 | median | 428 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block | 436 kB | 436 kB | 436 kB | median | 428 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.9 kB | 97.8 kB | 97.9 kB | median | 428 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.27 kB | 9.26 kB | 9.27 kB | median | 428 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 428 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-cpu | 0.853 | 0.852 | 0.854 | median | 428 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-cpu-block | 17.6 ms | 17.6 ms | 17.6 ms | median | 428 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-latency | 0.944 | 0.938 | 0.945 | median | 428 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-rate | 1.03 | 1.01 | 1.04 | median | 428 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>chain-wire-block | 444 kB | 444 kB | 444 kB | median | 428 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>finality | 212 ms | 212 ms | 213 ms | median | 428 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>finality-p99 | 265 ms | 265 ms | 265 ms | median | 428 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 4.31 | 4.31 | 4.31 | median | 258 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 92.1 | 91.7 | 92.2 | median | 258 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 11.4 MB | 11.4 MB | 11.4 MB | median | 258 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98 kB | 98 kB | 98 kB | median | 258 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 258 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 258 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 1 | 1 | 1 | median | 258 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 20.8 ms | 20.8 ms | 20.8 ms | median | 258 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.33 | 1.33 | 1.34 | median | 258 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.791 | 0.77 | 0.792 | median | 258 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 11.4 MB | 11.4 MB | 11.5 MB | median | 258 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 349 ms | 349 ms | 349 ms | median | 258 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 403 ms | 403 ms | 403 ms | median | 258 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 5.66 | 5.66 | 5.66 | median | 342 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 3.52 | 3.5 | 3.52 | median | 342 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 342 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-backfill | 0 B | 0 B | 18.8 B | median | 342 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97.9 kB | 97.9 kB | 97.9 kB | median | 342 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.23 kB | 9.23 kB | 9.23 kB | median | 342 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 342 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.445 | 0.445 | 0.446 | median | 342 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 9.24 ms | 9.23 ms | 9.24 ms | median | 342 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.95 | 0.949 | 0.956 | median | 342 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.01 | 1.04 | median | 342 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 444 kB | 444 kB | 444 kB | median | 342 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 250 ms | 250 ms | 250 ms | median | 342 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 302 ms | 302 ms | 302 ms | median | 342 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 7.1 | 7.1 | 7.1 | median | 425 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 92.3 | 92.3 | 92.5 | median | 425 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 425 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-backfill | 29.9 B | 15 B | 29.9 B | median | 425 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.1 kB | 98.1 kB | 98.1 kB | median | 425 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 11 MB | 11 MB | 11 MB | median | 425 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 425 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.995 | 0.994 | 0.997 | median | 425 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 20.6 ms | 20.5 ms | 20.6 ms | median | 425 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.969 | 0.963 | 0.97 | median | 425 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.03 | 1.01 | 1.04 | median | 425 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 11.5 MB | 11.5 MB | 11.5 MB | median | 425 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 218 ms | 218 ms | 218 ms | median | 425 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 270 ms | 269 ms | 270 ms | median | 425 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 23](#run-23)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 7.3 | 7.3 | 7.31 | median | 439 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 3.52 | 3.52 | 3.52 | median | 439 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 439 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-backfill | 58.2 B | 29.1 B | 58.3 B | median | 439 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.1 kB | 98 kB | 98.1 kB | median | 439 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.25 kB | 9.25 kB | 9.27 kB | median | 439 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 439 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.441 | 0.441 | 0.442 | median | 439 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 9.1 ms | 9.1 ms | 9.1 ms | median | 439 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 0.933 | 0.927 | 0.934 | median | 439 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 1.06 | 1.04 | 1.07 | median | 439 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 444 kB | 444 kB | 444 kB | median | 439 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 210 ms | 210 ms | 210 ms | median | 439 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 262 ms | 262 ms | 262 ms | median | 439 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, span-ms = 20000, group = locked

[Run 24](#run-24)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>block-rate | 5.65 | 5.65 | 5.66 | median | 339 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes | 3.52 | 3.51 | 3.53 | median | 339 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 339 |
| <a id="chain-bytes-block-backfill-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 37.6 B | 18.8 B | 56.4 B | median | 339 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 98.1 kB | 98 kB | 98.1 kB | median | 339 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 9.21 kB | 9.21 kB | 9.21 kB | median | 339 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-votes | 329 kB | 329 kB | 329 kB | median | 339 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-cpu | 0.483 | 0.483 | 0.483 | median | 339 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-cpu-block | 10.2 ms | 10.2 ms | 10.3 ms | median | 339 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-latency | 0.95 | 0.95 | 0.957 | median | 339 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.01 | 1.04 | median | 339 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-wire-block | 445 kB | 445 kB | 445 kB | median | 339 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>finality | 251 ms | 251 ms | 251 ms | median | 339 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>finality-p99 | 304 ms | 304 ms | 304 ms | median | 339 |

<a id="t34-n50-f16-group-costs"></a>

## t = 34, n = 50, f = 16, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t34-n50-f16-group-costs"></a>cost-assemble | 19.8 µs | 19.8 µs | 19.8 µs | median | 1 |
| <a id="cost-check-t34-n50-f16-group-costs"></a>cost-check | 64.6 µs | 64.6 µs | 64.6 µs | median | 1 |
| <a id="cost-form-t34-n50-f16-group-costs"></a>cost-form | 26.1 µs | 26.1 µs | 26.1 µs | median | 1 |
| <a id="cost-form-vote-t34-n50-f16-group-costs"></a>cost-form-vote | 3.08 µs | 3.08 µs | 3.08 µs | median | 1 |
| <a id="cost-hash-t34-n50-f16-group-costs"></a>cost-hash | 2.05 ms | 2.05 ms | 2.05 ms | median | 1 |
| <a id="cost-later-check-t34-n50-f16-group-costs"></a>cost-later-check | 58.2 µs | 58.2 µs | 58.2 µs | median | 1 |
| <a id="cost-later-form-t34-n50-f16-group-costs"></a>cost-later-form | 15.7 µs | 15.7 µs | 15.7 µs | median | 1 |
| <a id="cost-later-form-vote-t34-n50-f16-group-costs"></a>cost-later-form-vote | 2.65 µs | 2.65 µs | 2.65 µs | median | 1 |
| <a id="cost-sign-t34-n50-f16-group-costs"></a>cost-sign | 2.93 µs | 2.93 µs | 2.93 µs | median | 1 |
| <a id="cost-single-t34-n50-f16-group-costs"></a>cost-single | 3.05 µs | 3.05 µs | 3.05 µs | median | 1 |
| <a id="cost-vote-t34-n50-f16-group-costs"></a>cost-vote | 2.04 µs | 2.04 µs | 2.04 µs | median | 1 |
| <a id="cost-votes-t34-n50-f16-group-costs"></a>cost-votes | 1.58 µs | 1.58 µs | 1.58 µs | median | 1 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 1.45 | 1.43 | 1.46 | median | 259 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 529 | 528 | 532 | median | 259 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 18.5 MB | 18.5 MB | 18.6 MB | median | 259 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 19.5 kB | 19.5 kB | 19.8 kB | median | 259 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.14 kB | 1.14 kB | 1.14 kB | median | 259 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 18.1 MB | 18.1 MB | 18.2 MB | median | 259 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 387 kB | 387 kB | 388 kB | median | 259 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 1.25 | 1.25 | 1.25 | median | 259 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 30.5 ms | 30.5 ms | 30.6 ms | median | 259 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 5.74 | 5.73 | 5.76 | median | 259 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.177 | 0.174 | 0.177 | median | 259 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 18.5 MB | 18.5 MB | 18.6 MB | median | 259 |
| <a id="empty-views-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 1 | 1 | 2 | median | 259 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 1.04 s | 1.04 s | 1.05 s | median | 259 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 2.37 s | 2.23 s | 2.38 s | median | 259 |
| <a id="longest-gap-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 1.71 s | 1.64 s | 1.82 s | median | 259 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 9.26 | 9.22 | 9.26 | median | 1661 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 1661 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 1661 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 8.14 B | 8.11 B | 20.2 B | median | 1661 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 1661 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 12.2 kB | 12.2 kB | 12.2 kB | median | 1661 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 424 kB | 424 kB | 424 kB | median | 1661 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.463 | 0.463 | 0.463 | median | 1661 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 11.3 ms | 11.3 ms | 11.3 ms | median | 1661 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 0.87 | 0.869 | 0.87 | median | 1661 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 1.13 | 1.12 | 1.13 | median | 1661 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 447 kB | 447 kB | 447 kB | median | 1661 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 158 ms | 158 ms | 158 ms | median | 1661 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 197 ms | 187 ms | 198 ms | median | 1661 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 1 | 0.5 | 1 | median | 0 |
| <a id="longest-gap-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 5.58 | 5.54 | 5.62 | median | 1005 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 1005 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 1005 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 94.3 B | 77.1 B | 132 B | median | 1005 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 1005 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 12.6 kB | 12.6 kB | 12.6 kB | median | 1005 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 423 kB | 423 kB | 424 kB | median | 1005 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.472 | 0.472 | 0.473 | median | 1005 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 11.6 ms | 11.6 ms | 11.6 ms | median | 1005 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 1.29 | 1.29 | 1.31 | median | 1005 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.756 | 0.743 | 0.759 | median | 1005 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 447 kB | 447 kB | 447 kB | median | 1005 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 245 ms | 243 ms | 247 ms | median | 1005 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 276 ms | 269 ms | 277 ms | median | 1005 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 3.94 | 3.94 | 3.94 | median | 236 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 525 | 523 | 525 | median | 236 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 18.4 MB | 18.3 MB | 18.4 MB | median | 236 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 236 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 18 MB | 17.9 MB | 18 MB | median | 236 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 424 kB | 423 kB | 424 kB | median | 236 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 1.22 | 1.21 | 1.22 | median | 236 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 29.8 ms | 29.7 ms | 29.8 ms | median | 236 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 2.09 | 2.09 | 2.09 | median | 236 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 0.478 | 0.478 | 0.478 | median | 236 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 18.4 MB | 18.3 MB | 18.4 MB | median | 236 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 380 ms | 380 ms | 380 ms | median | 236 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 381 ms | 381 ms | 381 ms | median | 236 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 25](#run-25)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 9.4 | 9.4 | 9.4 | median | 564 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 564 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 564 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 564 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 12.2 kB | 12.2 kB | 12.2 kB | median | 564 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 424 kB | 424 kB | 424 kB | median | 564 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 0.458 | 0.458 | 0.458 | median | 564 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 11.2 ms | 11.2 ms | 11.2 ms | median | 564 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 0.868 | 0.868 | 0.868 | median | 564 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 1.14 | 1.14 | 1.14 | median | 564 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 447 kB | 447 kB | 447 kB | median | 564 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 158 ms | 158 ms | 158 ms | median | 564 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 564 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 0 | 0 | 0.2 | median | 8 |
| <a id="empty-views-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>empty-views | 5 | 4.5 | 7 | median | 8 |
| <a id="longest-gap-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>longest-gap | 20 s | 13.7 s | 20 s | median | 8 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 6.73 | 6.73 | 6.73 | median | 404 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 12.6 | 12.6 | 12.6 | median | 404 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 437 kB | 437 kB | 437 kB | median | 404 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 404 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 404 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 423 kB | 423 kB | 424 kB | median | 404 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.442 | 0.442 | 0.442 | median | 404 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 11.1 ms | 11.1 ms | 11.1 ms | median | 404 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.15 | 1.15 | 1.15 | median | 404 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.832 | 0.832 | 0.832 | median | 404 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 447 kB | 447 kB | 447 kB | median | 404 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 212 ms | 212 ms | 212 ms | median | 404 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 217 ms | 216 ms | 218 ms | median | 404 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 3.94 | 3.94 | 3.94 | median | 118 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 533 | 533 | 533 | median | 118 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 18.4 MB | 18.4 MB | 18.4 MB | median | 118 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.14 kB | 1.13 kB | 1.14 kB | median | 118 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 18 MB | 18 MB | 18 MB | median | 118 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 424 kB | 424 kB | 424 kB | median | 118 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.21 | 1.21 | 1.21 | median | 118 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 29.5 ms | 29.5 ms | 29.5 ms | median | 118 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 2.09 | 2.09 | 2.09 | median | 118 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.479 | 0.479 | 0.479 | median | 118 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 18.4 MB | 18.4 MB | 18.4 MB | median | 118 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 380 ms | 380 ms | 380 ms | median | 118 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 381 ms | 381 ms | 381 ms | median | 118 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 26](#run-26)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.41 | 9.4 | 9.41 | median | 282 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 12.6 | 12.6 | 12.7 | median | 282 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 437 kB | 437 kB | 438 kB | median | 282 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.13 kB | median | 282 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 282 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 423 kB | 423 kB | 425 kB | median | 282 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.428 | 0.427 | 0.428 | median | 282 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 10.5 ms | 10.4 ms | 10.5 ms | median | 282 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.867 | 0.867 | 0.867 | median | 282 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.14 | 1.14 | 1.14 | median | 282 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 447 kB | 447 kB | 448 kB | median | 282 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 158 ms | 158 ms | 158 ms | median | 282 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 282 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 27](#run-27)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 9.4 | 9.38 | 9.4 | median | 1126 |
| <a id="empty-views-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 1 | 0.5 | 1 | median | 1126 |
| <a id="join-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 559 | 550 | 560 | median | 1126 |
| <a id="join-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 115 MB | 106 MB | 116 MB | median | 1126 |
| <a id="join-bytes-backfill-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 77 MB | 76.2 MB | 77.6 MB | median | 1126 |
| <a id="join-time-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 6.25 s | 6.06 s | 6.33 s | median | 1126 |
| <a id="longest-gap-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 159 ms | 159 ms | 246 ms | median | 1126 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 28](#run-28)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.33 | 9.32 | 9.33 | median | 282 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 12.7 | 12.7 | 12.7 | median | 282 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 438 kB | 438 kB | 438 kB | median | 282 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 282 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 282 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 425 kB | 425 kB | 425 kB | median | 282 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.485 | 0.484 | 0.487 | median | 282 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 12.2 ms | 12.1 ms | 12.2 ms | median | 282 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.873 | 0.873 | 0.873 | median | 282 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.14 | 1.14 | 1.14 | median | 282 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 448 kB | 448 kB | 448 kB | median | 282 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 159 ms | 159 ms | 159 ms | median | 282 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 161 ms | 161 ms | 161 ms | median | 282 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 3.89 | 3.89 | 3.89 | median | 117 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 141 | 140 | 141 | median | 117 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 18.5 MB | 18.4 MB | 18.5 MB | median | 117 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 98.9 kB | 97.6 kB | 98.9 kB | median | 117 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 18 MB | 17.9 MB | 18 MB | median | 117 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 425 kB | 422 kB | 425 kB | median | 117 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.19 | 1.18 | 1.19 | median | 117 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 29.6 ms | 29.4 ms | 29.6 ms | median | 117 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.71 | 1.71 | 1.71 | median | 117 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.642 | 0.642 | 0.642 | median | 117 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 18.5 MB | 18.4 MB | 18.5 MB | median | 117 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 384 ms | 384 ms | 385 ms | median | 117 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 387 ms | 387 ms | 387 ms | median | 117 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 6.27 | 6.27 | 6.27 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 4.07 | 4.07 | 4.07 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 533 kB | 533 kB | 533 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 99 kB | 99 kB | 99 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 422 kB | 422 kB | 422 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.412 | 0.411 | 0.412 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 10.3 ms | 10.3 ms | 10.3 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.936 | 0.936 | 0.936 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 543 kB | 543 kB | 543 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 211 ms | 211 ms | 211 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 212 ms | 212 ms | 212 ms | median | 189 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>block-rate | 6.13 | 6.12 | 6.13 | median | 183 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes | 4.03 | 4.03 | 4.04 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block | 533 kB | 533 kB | 534 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-blocks | 98.1 kB | 98.1 kB | 98.3 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-certificates | 11.9 kB | 11.9 kB | 11.9 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-votes | 423 kB | 423 kB | 424 kB | median | 183 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu | 0.82 | 0.819 | 0.821 | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu-block | 20.4 ms | 20.4 ms | 20.4 ms | median | 183 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-latency | 0.963 | 0.963 | 0.963 | median | 183 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-wire-block | 543 kB | 543 kB | 544 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality | 216 ms | 216 ms | 216 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality-p99 | 217 ms | 217 ms | 217 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>empty-views | 9 | 9 | 11 | median | 0 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>longest-gap | 20 s | 20 s | 20 s | median | 0 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 1.49 | 1.49 | 1.49 | median | 90 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 4.09 | 4.09 | 4.09 | median | 90 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 537 kB | 537 kB | 537 kB | median | 90 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 99.2 kB | 99.1 kB | 99.2 kB | median | 90 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 90 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 426 kB | 426 kB | 426 kB | median | 90 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.459 | 0.459 | 0.459 | median | 90 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 11.6 ms | 11.6 ms | 11.6 ms | median | 90 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.04 | 1.04 | 1.04 | median | 90 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.958 | 0.958 | 0.958 | median | 90 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 548 kB | 548 kB | 548 kB | median | 90 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 734 ms | 734 ms | 734 ms | median | 90 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 736 ms | 736 ms | 736 ms | median | 90 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 3.94 | 3.94 | 3.94 | median | 120 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 140 | 140 | 140 | median | 120 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 18.5 MB | 18.5 MB | 18.5 MB | median | 120 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 97.6 kB | 97.6 kB | 97.6 kB | median | 120 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 18 MB | 18 MB | 18 MB | median | 120 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 419 kB | 419 kB | 419 kB | median | 120 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.2 | 1.19 | 1.2 | median | 120 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 29.7 ms | 29.7 ms | 29.8 ms | median | 120 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.69 | 1.69 | 1.69 | median | 120 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.648 | 0.648 | 0.648 | median | 120 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 18.5 MB | 18.5 MB | 18.5 MB | median | 120 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 380 ms | 380 ms | 380 ms | median | 120 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 381 ms | 381 ms | 381 ms | median | 120 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 2, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>block-rate | 6.16 | 6.16 | 6.16 | median | 183 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes | 4.06 | 4.06 | 4.06 | median | 183 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block | 538 kB | 538 kB | 538 kB | median | 183 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-blocks | 99.3 kB | 99.2 kB | 99.3 kB | median | 183 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 183 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-votes | 427 kB | 426 kB | 427 kB | median | 183 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-cpu | 0.601 | 0.6 | 0.601 | median | 183 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-cpu-block | 15 ms | 14.9 ms | 15 ms | median | 183 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-latency | 0.952 | 0.952 | 0.952 | median | 183 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 183 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-wire-block | 548 kB | 547 kB | 548 kB | median | 183 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>finality | 214 ms | 214 ms | 214 ms | median | 183 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>finality-p99 | 214 ms | 214 ms | 214 ms | median | 183 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 5, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>block-rate | 5.94 | 5.94 | 5.94 | median | 177 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes | 4.05 | 4.05 | 4.05 | median | 177 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block | 536 kB | 536 kB | 536 kB | median | 177 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-blocks | 99.6 kB | 99.6 kB | 99.6 kB | median | 177 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 177 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-votes | 425 kB | 425 kB | 425 kB | median | 177 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-cpu | 0.842 | 0.842 | 0.843 | median | 177 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-cpu-block | 21 ms | 21 ms | 21 ms | median | 177 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-latency | 0.979 | 0.979 | 0.979 | median | 177 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-rate | 0.976 | 0.976 | 0.976 | median | 177 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-wire-block | 546 kB | 546 kB | 546 kB | median | 177 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>finality | 220 ms | 220 ms | 220 ms | median | 177 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>finality-p99 | 220 ms | 220 ms | 220 ms | median | 177 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 6.31 | 6.31 | 6.31 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 4.03 | 4.03 | 4.05 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 534 kB | 534 kB | 536 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 98.5 kB | 98.5 kB | 99.2 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 423 kB | 423 kB | 425 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.434 | 0.433 | 0.434 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 10.8 ms | 10.8 ms | 10.8 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.934 | 0.934 | 0.934 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 546 kB | 545 kB | 547 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 210 ms | 210 ms | 210 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 210 ms | 210 ms | 210 ms | median | 189 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 27](#run-27)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 6.3 | 6.3 | 6.3 | median | 756 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0 | median | 756 |
| <a id="join-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 378 | 378 | 378 | median | 756 |
| <a id="join-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 112 MB | 107 MB | 114 MB | median | 756 |
| <a id="join-bytes-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 92.8 MB | 91.7 MB | 92.9 MB | median | 756 |
| <a id="join-time-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 4.59 s | 4.43 s | 4.71 s | median | 756 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 160 ms | 160 ms | 160 ms | median | 756 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.3 | 1.3 | 1.3 | median | 258 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 121 | 121 | 122 | median | 258 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 23 MB | 23 MB | 23 MB | median | 258 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 147 kB | 147 kB | median | 258 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 22.3 MB | 22.3 MB | 22.3 MB | median | 258 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 526 kB | 526 kB | 526 kB | median | 258 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 1.14 | 1.11 | 1.15 | median | 258 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 37 ms | 37 ms | 37 ms | median | 258 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 1.69 | 1.69 | 1.69 | median | 258 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 1.07 | 1.02 | 1.14 | median | 258 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 23 MB | 23 MB | 23 MB | median | 258 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 42 | 42 | 42 | median | 258 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 380 ms | 380 ms | 380 ms | median | 258 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 381 ms | 381 ms | 381 ms | median | 258 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 22.3 s | 22.3 s | 22.3 s | median | 258 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.49 | 1.49 | 1.49 | median | 387 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 3.62 | 3.61 | 3.65 | median | 387 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 686 kB | 686 kB | 686 kB | median | 387 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 147 kB | 147 kB | median | 387 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 13.6 kB | 13.6 kB | 13.6 kB | median | 387 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 526 kB | 526 kB | 526 kB | median | 387 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.412 | 0.404 | 0.417 | median | 387 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 13.4 ms | 13.4 ms | 13.4 ms | median | 387 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.934 | 0.934 | 0.934 | median | 387 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 1.22 | 1.16 | 1.3 | median | 387 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 699 kB | 699 kB | 699 kB | median | 387 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 63 | 63 | 63 | median | 387 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 210 ms | 210 ms | 210 ms | median | 387 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 210 ms | 210 ms | 210 ms | median | 387 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 22.2 s | 22.2 s | 22.3 s | median | 387 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 3.5 | 3.5 | 3.5 | median | 315 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 120 | 119 | 121 | median | 315 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 18.4 MB | 18.4 MB | 18.4 MB | median | 315 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 65.8 kB | 65.4 kB | 65.8 kB | median | 315 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 88 kB | 88 kB | 88 kB | median | 315 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 17.9 MB | 17.9 MB | 17.9 MB | median | 315 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 341 kB | 341 kB | 341 kB | median | 315 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 1.25 | 1.24 | 1.26 | median | 315 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 25.2 ms | 25.2 ms | 25.2 ms | median | 315 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.46 | 1.46 | 1.46 | median | 315 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.652 | 0.65 | 0.66 | median | 315 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 18.4 MB | 18.4 MB | 18.4 MB | median | 315 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 315 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 380 ms | 380 ms | 380 ms | median | 315 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 835 ms | 835 ms | 835 ms | median | 315 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 334 ms | 334 ms | 335 ms | median | 315 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 4.83 | 4.82 | 4.83 | median | 434 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 3.46 | 3.42 | 3.48 | median | 434 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 530 kB | 528 kB | 534 kB | median | 434 |
| <a id="chain-bytes-block-backfill-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 62.7 kB | 60.2 kB | 64.4 kB | median | 434 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 88 kB | 88 kB | 88.3 kB | median | 434 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 40 kB | 40 kB | 40.2 kB | median | 434 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 340 kB | 340 kB | 341 kB | median | 434 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.488 | 0.482 | 0.491 | median | 434 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 9.81 ms | 9.81 ms | 9.85 ms | median | 434 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.814 | 0.814 | 0.814 | median | 434 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.901 | 0.898 | 0.909 | median | 434 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 539 kB | 537 kB | 543 kB | median | 434 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 434 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 212 ms | 212 ms | 212 ms | median | 434 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 642 ms | 618 ms | 643 ms | median | 434 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 359 ms | 358 ms | 360 ms | median | 434 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 6.15 | 6.15 | 6.15 | median | 369 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 3.55 | 3.54 | 3.57 | median | 369 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 445 kB | 445 kB | 446 kB | median | 369 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 97 kB | 97 kB | 97 kB | median | 369 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 8.89 kB | 8.89 kB | 8.89 kB | median | 369 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 339 kB | 339 kB | 340 kB | median | 369 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.35 | 0.347 | 0.351 | median | 369 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 10.8 ms | 10.8 ms | 10.8 ms | median | 369 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.93 | 0.93 | 0.93 | median | 369 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.17 | 1.17 | 1.18 | median | 369 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 453 kB | 453 kB | 454 kB | median | 369 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 50 | 50 | 50 | median | 369 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 194 ms | 194 ms | 194 ms | median | 369 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 196 ms | 196 ms | 196 ms | median | 369 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 1.26 s | 1.26 s | 1.26 s | median | 369 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 5.95 | 5.95 | 5.95 | median | 357 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 3.69 | 3.68 | 3.7 | median | 357 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 460 kB | 459 kB | 460 kB | median | 357 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 98.6 kB | 98.2 kB | 98.6 kB | median | 357 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 9.1 kB | 9.08 kB | 9.1 kB | median | 357 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 352 kB | 352 kB | 352 kB | median | 357 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.374 | 0.37 | 0.38 | median | 357 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 11.1 ms | 11.1 ms | 11.1 ms | median | 357 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.929 | 0.929 | 0.929 | median | 357 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.09 | 1.08 | 1.1 | median | 357 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 467 kB | 467 kB | 468 kB | median | 357 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 59 | 59 | 59 | median | 357 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 194 ms | 194 ms | 194 ms | median | 357 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 195 ms | 195 ms | 195 ms | median | 357 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 196 ms | 196 ms | 197 ms | median | 357 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 2.83 | 2.83 | 2.83 | median | 255 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 123 | 122 | 123 | median | 255 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 23 MB | 23 MB | 23 MB | median | 255 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 147 kB | 147 kB | median | 255 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 22.4 MB | 22.4 MB | 22.4 MB | median | 255 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 527 kB | 527 kB | 527 kB | median | 255 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 1.02 | 1.01 | 1.02 | median | 255 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 31.7 ms | 31.7 ms | 31.7 ms | median | 255 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.7 | 1.7 | 1.7 | median | 255 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.664 | 0.654 | 0.669 | median | 255 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 23.1 MB | 23.1 MB | 23.1 MB | median | 255 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 42 | 42 | 42 | median | 255 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 385 ms | 385 ms | 385 ms | median | 255 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 387 ms | 387 ms | 387 ms | median | 255 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.7 s | 5.7 s | 5.7 s | median | 255 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 30](#run-30)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 4.37 | 4.35 | 4.4 | median | 394 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 3.72 | 3.71 | 3.74 | median | 394 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 702 kB | 698 kB | 704 kB | median | 394 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 147 kB | 146 kB | 147 kB | median | 394 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 13.8 kB | 13.7 kB | 13.8 kB | median | 394 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 542 kB | 538 kB | 544 kB | median | 394 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.395 | 0.392 | 0.397 | median | 394 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 12.3 ms | 12.2 ms | 12.4 ms | median | 394 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.942 | 0.942 | 0.942 | median | 394 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.02 | 1.02 | 1.03 | median | 394 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 715 kB | 710 kB | 717 kB | median | 394 |
| <a id="empty-views-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 74 | 71.5 | 74.5 | median | 394 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 214 ms | 213 ms | 214 ms | median | 394 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 215 ms | 215 ms | 215 ms | median | 394 |
| <a id="longest-gap-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.8 s | 5.78 s | 6.05 s | median | 394 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 3.95 | 3.95 | 3.95 | median | 120 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 140 | 140 | 140 | median | 120 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 18.5 MB | 18.5 MB | 18.5 MB | median | 120 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 97.4 kB | 97.4 kB | 97.4 kB | median | 120 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 18 MB | 18 MB | 18 MB | median | 120 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 419 kB | 419 kB | 419 kB | median | 120 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.2 | 1.2 | 1.2 | median | 120 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 29.7 ms | 29.7 ms | 29.7 ms | median | 120 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.69 | 1.69 | 1.69 | median | 120 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.647 | 0.647 | 0.647 | median | 120 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 18.5 MB | 18.5 MB | 18.5 MB | median | 120 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 380 ms | 380 ms | 380 ms | median | 120 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 380 ms | 380 ms | 380 ms | median | 120 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 29](#run-29)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 6.31 | 6.31 | 6.31 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 4.06 | 4.05 | 4.07 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 536 kB | 535 kB | 537 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 98.3 kB | 98.3 kB | 99.1 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 11.9 kB | 11.9 kB | 12 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 426 kB | 424 kB | 426 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.437 | 0.436 | 0.437 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 10.8 ms | 10.8 ms | 10.8 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.936 | 0.936 | 0.936 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 546 kB | 545 kB | 547 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 210 ms | 210 ms | 210 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 210 ms | 210 ms | 210 ms | median | 189 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 31](#run-31)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 6.28 | 6.28 | 6.28 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 4.09 | 4.07 | 4.09 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 535 kB | 533 kB | 535 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 98.8 kB | 98.1 kB | 98.8 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 424 kB | 423 kB | 425 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.509 | 0.504 | 0.519 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 13.1 ms | 13.1 ms | 13.4 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.937 | 0.936 | 0.937 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 544 kB | 542 kB | 545 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 211 ms | 211 ms | 212 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 214 ms | 214 ms | 214 ms | median | 189 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 32](#run-32)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 6.28 | 6.28 | 6.28 | median | 189 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 4.1 | 4.1 | 4.1 | median | 189 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 536 kB | 536 kB | 536 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 98.9 kB | 98.8 kB | 98.9 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 12 kB | 12 kB | 12 kB | median | 189 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 425 kB | 425 kB | 425 kB | median | 189 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.499 | 0.498 | 0.503 | median | 189 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 12.7 ms | 12.7 ms | 12.8 ms | median | 189 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.937 | 0.937 | 0.937 | median | 189 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 189 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 546 kB | 546 kB | 546 kB | median | 189 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 211 ms | 211 ms | 211 ms | median | 189 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 213 ms | 213 ms | 214 ms | median | 189 |

<a id="t43-n64-f21-group-costs"></a>

## t = 43, n = 64, f = 21, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t43-n64-f21-group-costs"></a>cost-assemble | 27.5 µs | 27.5 µs | 27.5 µs | median | 1 |
| <a id="cost-check-t43-n64-f21-group-costs"></a>cost-check | 81.9 µs | 81.9 µs | 81.9 µs | median | 1 |
| <a id="cost-form-t43-n64-f21-group-costs"></a>cost-form | 34.1 µs | 34.1 µs | 34.1 µs | median | 1 |
| <a id="cost-form-vote-t43-n64-f21-group-costs"></a>cost-form-vote | 2.71 µs | 2.71 µs | 2.71 µs | median | 1 |
| <a id="cost-hash-t43-n64-f21-group-costs"></a>cost-hash | 2.04 ms | 2.04 ms | 2.04 ms | median | 1 |
| <a id="cost-later-check-t43-n64-f21-group-costs"></a>cost-later-check | 76.6 µs | 76.6 µs | 76.6 µs | median | 1 |
| <a id="cost-later-form-t43-n64-f21-group-costs"></a>cost-later-form | 21.3 µs | 21.3 µs | 21.3 µs | median | 1 |
| <a id="cost-later-form-vote-t43-n64-f21-group-costs"></a>cost-later-form-vote | 2.73 µs | 2.73 µs | 2.73 µs | median | 1 |
| <a id="cost-sign-t43-n64-f21-group-costs"></a>cost-sign | 2.97 µs | 2.97 µs | 2.97 µs | median | 1 |
| <a id="cost-single-t43-n64-f21-group-costs"></a>cost-single | 3.27 µs | 3.27 µs | 3.27 µs | median | 1 |
| <a id="cost-vote-t43-n64-f21-group-costs"></a>cost-vote | 2.19 µs | 2.19 µs | 2.19 µs | median | 1 |
| <a id="cost-votes-t43-n64-f21-group-costs"></a>cost-votes | 1.46 µs | 1.46 µs | 1.46 µs | median | 1 |

<a id="t43-n64-f21-library-ml-dsa-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-ml-dsa-keys-cached-threads1"></a>verify-time | 4.59 ms | 4.59 ms | 4.6 ms | median | 62 |
| <a id="wall-form-notarization-t43-n64-f21-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 4.6 ms | 4.6 ms | 4.6 ms | median | 62 |

<a id="t43-n64-f21-library-ml-dsa-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-ml-dsa-keys-cached-threads4"></a>verify-time | 1.24 ms | 1.23 ms | 1.24 ms | median | 62 |
| <a id="wall-form-notarization-t43-n64-f21-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 1.25 ms | 1.25 ms | 1.26 ms | median | 62 |

<a id="t43-n64-f21-library-ml-dsa-keys-cached"></a>

## t = 43, n = 64, f = 21, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 107 µs | 107 µs | 107 µs | median | 1984 |

<a id="t43-n64-f21-library-mldsa-keys-cached-threads1"></a>

## t = 43, n = 64, f = 21, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-mldsa-keys-cached-threads1"></a>verify-time | 1.34 ms | 1.33 ms | 1.34 ms | median | 124 |
| <a id="wall-form-notarization-t43-n64-f21-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 1.41 ms | 1.41 ms | 1.42 ms | median | 124 |

<a id="t43-n64-f21-library-mldsa-keys-cached-threads4"></a>

## t = 43, n = 64, f = 21, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-mldsa-keys-cached-threads4"></a>verify-time | 378 µs | 377 µs | 382 µs | median | 496 |
| <a id="wall-form-notarization-t43-n64-f21-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 400 µs | 399 µs | 403 µs | median | 496 |

<a id="t43-n64-f21-library-mldsa-keys-cached"></a>

## t = 43, n = 64, f = 21, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.8 µs | 29.7 µs | 29.8 µs | median | 7936 |

<a id="t43-n64-f21-variant-simplex-keys-cached"></a>

## t = 43, n = 64, f = 21, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t43-n64-f21-variant-simplex-keys-cached"></a>cpu-form-finalization | 1.6 ms | 1.59 ms | 1.61 ms | median | 31 |
| <a id="cpu-form-notarization-t43-n64-f21-variant-simplex-keys-cached"></a>cpu-form-notarization | 1.52 ms | 1.5 ms | 1.54 ms | median | 31 |
| <a id="cpu-view-t43-n64-f21-variant-simplex-keys-cached"></a>cpu-view | 4.29 ms | 4.23 ms | 4.36 ms | median | 31 |
| <a id="verify-time-t43-n64-f21-variant-simplex-keys-cached"></a>verify-time | 1.31 ms | 1.3 ms | 1.32 ms | median | 31 |

<a id="t43-n64-f21-library-aws-lc-keys-parsed-threads1"></a>

## t = 43, n = 64, f = 21, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-aws-lc-keys-parsed-threads1"></a>verify-time | 2.23 ms | 2.23 ms | 2.23 ms | median | 124 |
| <a id="wall-form-notarization-t43-n64-f21-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 2.25 ms | 2.25 ms | 2.26 ms | median | 124 |

<a id="t43-n64-f21-library-aws-lc-keys-parsed-threads4"></a>

## t = 43, n = 64, f = 21, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t43-n64-f21-library-aws-lc-keys-parsed-threads4"></a>verify-time | 627 µs | 626 µs | 631 µs | median | 496 |
| <a id="wall-form-notarization-t43-n64-f21-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 646 µs | 643 µs | 649 µs | median | 248 |

<a id="t43-n64-f21-library-aws-lc-keys-parsed"></a>

## t = 43, n = 64, f = 21, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t43-n64-f21-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52.3 µs | 52.2 µs | 52.4 µs | median | 3968 |

<a id="t43-n64-f21-library-aws-lc-signs-mldsa"></a>

## t = 43, n = 64, f = 21, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t43-n64-f21-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 628 µs | 588 µs | 712 µs | median | 496 |

<a id="t43-n64-f21-library-aws-lc"></a>

## t = 43, n = 64, f = 21, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-aws-lc"></a>cert-bytes | 142 kB | 142 kB | 142 kB | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-aws-lc"></a>cpu-assemble | 7.46 µs | 7.45 µs | 7.47 µs | median | 31744 |
| <a id="verify-time-known-t43-n64-f21-library-aws-lc"></a>verify-time-known | 18.4 µs | 18.3 µs | 18.4 µs | median | 15872 |
| <a id="vote-bytes-t43-n64-f21-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t43-n64-f21-library-ml-dsa"></a>

## t = 43, n = 64, f = 21, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-ml-dsa"></a>cert-bytes | 142 kB | 142 kB | 142 kB | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-ml-dsa"></a>cpu-assemble | 7.64 µs | 7.63 µs | 7.65 µs | median | 31744 |
| <a id="cpu-sign-vote-t43-n64-f21-library-ml-dsa"></a>cpu-sign-vote | 2.17 ms | 1.32 ms | 2.77 ms | median | 62 |
| <a id="verify-time-known-t43-n64-f21-library-ml-dsa"></a>verify-time-known | 21.3 µs | 21.3 µs | 21.4 µs | median | 7936 |
| <a id="vote-bytes-t43-n64-f21-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t43-n64-f21-library-mldsa"></a>

## t = 43, n = 64, f = 21, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-library-mldsa"></a>cert-bytes | 142 kB | 142 kB | 142 kB | mean | 1 |
| <a id="cpu-assemble-t43-n64-f21-library-mldsa"></a>cpu-assemble | 7.47 µs | 7.46 µs | 7.47 µs | median | 31744 |
| <a id="cpu-sign-vote-t43-n64-f21-library-mldsa"></a>cpu-sign-vote | 594 µs | 553 µs | 675 µs | median | 496 |
| <a id="verify-time-known-t43-n64-f21-library-mldsa"></a>verify-time-known | 18.1 µs | 18.1 µs | 18.1 µs | median | 15872 |
| <a id="vote-bytes-t43-n64-f21-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t43-n64-f21-variant-simplex"></a>

## t = 43, n = 64, f = 21, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t43-n64-f21-variant-simplex"></a>cert-bytes | 142 kB | 142 kB | 142 kB | mean | 1 |
| <a id="cpu-sign-vote-t43-n64-f21-variant-simplex"></a>cpu-sign-vote | 590 µs | 534 µs | 632 µs | median | 2666 |
| <a id="vote-bytes-t43-n64-f21-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 33](#run-33)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 2.1 | 2.1 | 2.1 | median | 63 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 837 | 837 | 837 | median | 63 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 44.6 MB | 44.6 MB | 44.6 MB | median | 63 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 63 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 44 MB | 44 MB | 44 MB | median | 63 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 667 kB | 667 kB | 667 kB | median | 63 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.76 | 1.76 | 1.76 | median | 63 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 62.2 ms | 62.2 ms | 62.2 ms | median | 63 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 3.67 | 3.67 | 3.67 | median | 63 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.273 | 0.273 | 0.273 | median | 63 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 44.7 MB | 44.7 MB | 44.7 MB | median | 63 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 715 ms | 715 ms | 715 ms | median | 63 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 717 ms | 717 ms | 717 ms | median | 63 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 34](#run-34)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.16 | 9.16 | 9.16 | median | 274 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 12.9 | 12.9 | 12.9 | median | 274 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 689 kB | 688 kB | 689 kB | median | 274 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.14 kB | 1.14 kB | 1.14 kB | median | 274 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 19.8 kB | 19.8 kB | 19.8 kB | median | 274 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 668 kB | 667 kB | 668 kB | median | 274 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.438 | 0.437 | 0.438 | median | 274 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 15.4 ms | 15.4 ms | 15.5 ms | median | 274 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.827 | 0.827 | 0.827 | median | 274 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.19 | 1.19 | 1.19 | median | 274 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 705 kB | 704 kB | 705 kB | median | 274 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 161 ms | 161 ms | 161 ms | median | 274 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 274 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 35](#run-35)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.03 | 9.03 | 9.03 | median | 273 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 12.9 | 12.9 | 12.9 | median | 273 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 688 kB | 688 kB | 688 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.13 kB | 1.13 kB | 1.13 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 19.8 kB | 19.8 kB | 19.8 kB | median | 273 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 667 kB | 667 kB | 667 kB | median | 273 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.521 | 0.52 | 0.523 | median | 273 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 19.1 ms | 19.1 ms | 19.1 ms | median | 273 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.836 | 0.836 | 0.836 | median | 273 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.18 | 1.18 | 1.18 | median | 273 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 704 kB | 704 kB | 704 kB | median | 273 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 164 ms | 164 ms | 164 ms | median | 273 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 168 ms | 168 ms | 168 ms | median | 273 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, group = table

[Run 34](#run-34)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>block-rate | 5.06 | 5.06 | 5.06 | median | 153 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes | 5.18 | 5.18 | 5.18 | median | 153 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block | 782 kB | 781 kB | 782 kB | median | 153 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-blocks | 98 kB | 97.9 kB | 98 kB | median | 153 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-certificates | 19.8 kB | 19.7 kB | 19.8 kB | median | 153 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-votes | 664 kB | 664 kB | 664 kB | median | 153 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu | 0.811 | 0.811 | 0.811 | median | 153 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu-block | 29.2 ms | 29.2 ms | 29.2 ms | median | 153 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-latency | 0.961 | 0.961 | 0.961 | median | 153 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 153 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-wire-block | 798 kB | 797 kB | 798 kB | median | 153 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality | 253 ms | 253 ms | 253 ms | median | 153 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality-p99 | 254 ms | 254 ms | 254 ms | median | 153 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 33](#run-33)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 2.1 | 2.1 | 2.1 | median | 63 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 297 | 297 | 297 | median | 63 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 44.8 MB | 44.8 MB | 44.8 MB | median | 63 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 99.3 kB | 99.3 kB | 99.3 kB | median | 63 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 44 MB | 44 MB | 44 MB | median | 63 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 667 kB | 667 kB | 667 kB | median | 63 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 1.74 | 1.74 | 1.74 | median | 63 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 62.5 ms | 62.5 ms | 62.5 ms | median | 63 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 2.71 | 2.71 | 2.71 | median | 63 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.417 | 0.417 | 0.417 | median | 63 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 44.8 MB | 44.8 MB | 44.8 MB | median | 63 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 715 ms | 715 ms | 715 ms | median | 63 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 717 ms | 717 ms | 717 ms | median | 63 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 34](#run-34)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 5.23 | 5.23 | 5.23 | median | 157 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 5.23 | 5.22 | 5.25 | median | 157 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 789 kB | 788 kB | 792 kB | median | 157 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 100 kB | 99.5 kB | 100 kB | median | 157 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 19.9 kB | 19.9 kB | 20 kB | median | 157 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 670 kB | 669 kB | 672 kB | median | 157 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.441 | 0.441 | 0.441 | median | 157 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 15.9 ms | 15.8 ms | 15.9 ms | median | 157 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.922 | 0.922 | 0.922 | median | 157 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 157 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 805 kB | 803 kB | 807 kB | median | 157 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 243 ms | 243 ms | 243 ms | median | 157 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 244 ms | 244 ms | 244 ms | median | 157 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 36](#run-36)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 5.2 | 5.2 | 5.2 | median | 156 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 5.2 | 5.19 | 5.2 | median | 156 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 786 kB | 785 kB | 786 kB | median | 156 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 99.1 kB | 99 kB | 99.1 kB | median | 156 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 19.9 kB | 19.8 kB | 19.9 kB | median | 156 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 667 kB | 667 kB | 668 kB | median | 156 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.523 | 0.522 | 0.524 | median | 156 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 19.3 ms | 19.3 ms | 19.4 ms | median | 156 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.928 | 0.927 | 0.928 | median | 156 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 156 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 801 kB | 801 kB | 801 kB | median | 156 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 246 ms | 246 ms | 246 ms | median | 156 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 249 ms | 249 ms | 249 ms | median | 156 |

<a id="t67-n100-f33-group-costs"></a>

## t = 67, n = 100, f = 33, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t67-n100-f33-group-costs"></a>cost-assemble | 34.9 µs | 34.9 µs | 34.9 µs | median | 1 |
| <a id="cost-check-t67-n100-f33-group-costs"></a>cost-check | 132 µs | 132 µs | 132 µs | median | 1 |
| <a id="cost-form-t67-n100-f33-group-costs"></a>cost-form | 110 µs | 110 µs | 110 µs | median | 1 |
| <a id="cost-form-vote-t67-n100-f33-group-costs"></a>cost-form-vote | 2.88 µs | 2.88 µs | 2.88 µs | median | 1 |
| <a id="cost-hash-t67-n100-f33-group-costs"></a>cost-hash | 2.04 ms | 2.04 ms | 2.04 ms | median | 1 |
| <a id="cost-later-check-t67-n100-f33-group-costs"></a>cost-later-check | 150 µs | 150 µs | 150 µs | median | 1 |
| <a id="cost-later-form-t67-n100-f33-group-costs"></a>cost-later-form | 56 µs | 56 µs | 56 µs | median | 1 |
| <a id="cost-later-form-vote-t67-n100-f33-group-costs"></a>cost-later-form-vote | 2.37 µs | 2.37 µs | 2.37 µs | median | 1 |
| <a id="cost-sign-t67-n100-f33-group-costs"></a>cost-sign | 3.07 µs | 3.07 µs | 3.07 µs | median | 1 |
| <a id="cost-single-t67-n100-f33-group-costs"></a>cost-single | 4.01 µs | 4.01 µs | 4.01 µs | median | 1 |
| <a id="cost-vote-t67-n100-f33-group-costs"></a>cost-vote | 5.44 µs | 5.44 µs | 5.44 µs | median | 1 |
| <a id="cost-votes-t67-n100-f33-group-costs"></a>cost-votes | 0 ms | 0 ms | 0 ms | median | 1 |

<a id="t67-n100-f33-library-ml-dsa-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-ml-dsa-keys-cached-threads1"></a>verify-time | 7.17 ms | 7.17 ms | 7.18 ms | median | 31 |
| <a id="wall-form-notarization-t67-n100-f33-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 7.2 ms | 7.19 ms | 7.21 ms | median | 31 |

<a id="t67-n100-f33-library-ml-dsa-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-ml-dsa-keys-cached-threads4"></a>verify-time | 1.91 ms | 1.91 ms | 1.92 ms | median | 62 |
| <a id="wall-form-notarization-t67-n100-f33-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 1.93 ms | 1.92 ms | 1.94 ms | median | 62 |

<a id="t67-n100-f33-library-ml-dsa-keys-cached"></a>

## t = 67, n = 100, f = 33, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 107 µs | 107 µs | 107 µs | median | 1984 |

<a id="t67-n100-f33-library-mldsa-keys-cached-threads1"></a>

## t = 67, n = 100, f = 33, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-mldsa-keys-cached-threads1"></a>verify-time | 2.02 ms | 2.01 ms | 2.02 ms | median | 124 |
| <a id="wall-form-notarization-t67-n100-f33-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 2.08 ms | 2.07 ms | 2.1 ms | median | 124 |

<a id="t67-n100-f33-library-mldsa-keys-cached-threads4"></a>

## t = 67, n = 100, f = 33, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-mldsa-keys-cached-threads4"></a>verify-time | 581 µs | 579 µs | 583 µs | median | 496 |
| <a id="wall-form-notarization-t67-n100-f33-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 617 µs | 612 µs | 623 µs | median | 496 |

<a id="t67-n100-f33-library-mldsa-keys-cached"></a>

## t = 67, n = 100, f = 33, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.8 µs | 29.7 µs | 29.8 µs | median | 7936 |

<a id="t67-n100-f33-variant-simplex-keys-cached"></a>

## t = 67, n = 100, f = 33, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t67-n100-f33-variant-simplex-keys-cached"></a>cpu-form-finalization | 2.52 ms | 2.51 ms | 2.56 ms | median | 31 |
| <a id="cpu-form-notarization-t67-n100-f33-variant-simplex-keys-cached"></a>cpu-form-notarization | 2.4 ms | 2.38 ms | 2.43 ms | median | 31 |
| <a id="cpu-view-t67-n100-f33-variant-simplex-keys-cached"></a>cpu-view | 6.09 ms | 6.03 ms | 6.15 ms | median | 31 |
| <a id="verify-time-t67-n100-f33-variant-simplex-keys-cached"></a>verify-time | 2.11 ms | 2.11 ms | 2.13 ms | median | 31 |

<a id="t67-n100-f33-library-aws-lc-keys-parsed-threads1"></a>

## t = 67, n = 100, f = 33, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-aws-lc-keys-parsed-threads1"></a>verify-time | 3.48 ms | 3.48 ms | 3.49 ms | median | 62 |
| <a id="wall-form-notarization-t67-n100-f33-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 3.52 ms | 3.52 ms | 3.53 ms | median | 62 |

<a id="t67-n100-f33-library-aws-lc-keys-parsed-threads4"></a>

## t = 67, n = 100, f = 33, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f33-library-aws-lc-keys-parsed-threads4"></a>verify-time | 963 µs | 956 µs | 971 µs | median | 248 |
| <a id="wall-form-notarization-t67-n100-f33-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 990 µs | 985 µs | 994 µs | median | 248 |

<a id="t67-n100-f33-library-aws-lc-keys-parsed"></a>

## t = 67, n = 100, f = 33, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t67-n100-f33-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52.5 µs | 52.5 µs | 52.6 µs | median | 3968 |

<a id="t67-n100-f33-library-aws-lc-signs-mldsa"></a>

## t = 67, n = 100, f = 33, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t67-n100-f33-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 575 µs | 533 µs | 694 µs | median | 496 |

<a id="t67-n100-f33-library-aws-lc"></a>

## t = 67, n = 100, f = 33, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-aws-lc"></a>cert-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-aws-lc"></a>cpu-assemble | 11.3 µs | 11.3 µs | 11.3 µs | median | 15872 |
| <a id="verify-time-known-t67-n100-f33-library-aws-lc"></a>verify-time-known | 28 µs | 28 µs | 28.1 µs | median | 7936 |
| <a id="vote-bytes-t67-n100-f33-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f33-library-ml-dsa"></a>

## t = 67, n = 100, f = 33, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-ml-dsa"></a>cert-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-ml-dsa"></a>cpu-assemble | 11.3 µs | 11.3 µs | 11.3 µs | median | 15872 |
| <a id="cpu-sign-vote-t67-n100-f33-library-ml-dsa"></a>cpu-sign-vote | 1.83 ms | 1.21 ms | 2.18 ms | median | 62 |
| <a id="verify-time-known-t67-n100-f33-library-ml-dsa"></a>verify-time-known | 27.6 µs | 27.3 µs | 27.8 µs | median | 31 |
| <a id="vote-bytes-t67-n100-f33-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f33-library-mldsa"></a>

## t = 67, n = 100, f = 33, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-library-mldsa"></a>cert-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="cpu-assemble-t67-n100-f33-library-mldsa"></a>cpu-assemble | 11.2 µs | 11.2 µs | 11.2 µs | median | 15872 |
| <a id="cpu-sign-vote-t67-n100-f33-library-mldsa"></a>cpu-sign-vote | 539 µs | 499 µs | 656 µs | median | 496 |
| <a id="verify-time-known-t67-n100-f33-library-mldsa"></a>verify-time-known | 27.8 µs | 27.8 µs | 27.8 µs | median | 7936 |
| <a id="vote-bytes-t67-n100-f33-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f33-variant-simplex"></a>

## t = 67, n = 100, f = 33, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t67-n100-f33-variant-simplex"></a>cert-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="cpu-sign-vote-t67-n100-f33-variant-simplex"></a>cpu-sign-vote | 584 µs | 554 µs | 616 µs | median | 4154 |
| <a id="vote-bytes-t67-n100-f33-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f66-library-mldsa-keys-cached"></a>

## t = 67, n = 100, f = 66, library = mldsa, keys = cached

[Run 37](#run-37)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-library-mldsa-keys-cached"></a>verify-time | 1.93 ms | 1.92 ms | 1.93 ms | median | 124 |

<a id="t67-n100-f66-library-vector-messages-each-keys-cached"></a>

## t = 67, n = 100, f = 66, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t67-n100-f66-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-library-vector-messages-each-keys-cached"></a>verify-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-library-vector-messages-each-keys-cached"></a>verify-time | 333 µs | 330 µs | 335 µs | median | 496 |

<a id="t67-n100-f66-library-vector-messages-one-keys-cached"></a>

## t = 67, n = 100, f = 66, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t67-n100-f66-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-library-vector-messages-one-keys-cached"></a>verify-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-library-vector-messages-one-keys-cached"></a>verify-time | 331 µs | 329 µs | 335 µs | median | 496 |

<a id="t67-n100-f66-library-aws-lc"></a>

## t = 67, n = 100, f = 66, library = aws-lc

[Run 37](#run-37)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t67-n100-f66-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 7 |
| <a id="bytes-keygen-t67-n100-f66-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 7 |
| <a id="bytes-later-t67-n100-f66-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="bytes-online-t67-n100-f66-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f66-library-aws-lc"></a>coordinator-bytes-later | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="coordinator-bytes-online-t67-n100-f66-library-aws-lc"></a>coordinator-bytes-online | 2.14 kB | 2.14 kB | 2.14 kB | mean | 350 |
| <a id="cpu-coordinator-t67-n100-f66-library-aws-lc"></a>cpu-coordinator | 3.59 ms | 3.58 ms | 3.6 ms | median | 350 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f66-library-aws-lc"></a>cpu-coordinator-online | 3.59 ms | 3.58 ms | 3.6 ms | median | 350 |
| <a id="cpu-party-t67-n100-f66-library-aws-lc"></a>cpu-party | 212 µs | 208 µs | 215 µs | median | 350 |
| <a id="cpu-party-keygen-t67-n100-f66-library-aws-lc"></a>cpu-party-keygen | 77.2 µs | 76.1 µs | 82.5 µs | median | 7 |
| <a id="cpu-party-mean-t67-n100-f66-library-aws-lc"></a>cpu-party-mean | 175 µs | 173 µs | 176 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-library-aws-lc"></a>cpu-party-mean-keygen | 56.2 µs | 56.1 µs | 56.4 µs | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f66-library-aws-lc"></a>cpu-party-mean-online | 175 µs | 173 µs | 176 µs | median | 350 |
| <a id="cpu-party-online-t67-n100-f66-library-aws-lc"></a>cpu-party-online | 212 µs | 208 µs | 215 µs | median | 350 |
| <a id="in-bytes-keygen-t67-n100-f66-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t67-n100-f66-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t67-n100-f66-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t67-n100-f66-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t67-n100-f66-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t67-n100-f66-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t67-n100-f66-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 7 |
| <a id="verify-bytes-t67-n100-f66-library-aws-lc"></a>verify-bytes | 222 kB | 222 kB | 222 kB | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f66-library-aws-lc"></a>verify-bytes-first | 417 kB | 417 kB | 417 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-library-aws-lc"></a>verify-time | 3.47 ms | 3.46 ms | 3.49 ms | median | 62 |
| <a id="wall-t67-n100-f66-library-aws-lc"></a>wall | 4.2 ms | 4.18 ms | 4.21 ms | median | 350 |
| <a id="wall-first-t67-n100-f66-library-aws-lc"></a>wall-first | 4.22 ms | 4.19 ms | 4.32 ms | median | 7 |
| <a id="wall-keygen-t67-n100-f66-library-aws-lc"></a>wall-keygen | 77.2 µs | 76.1 µs | 82.5 µs | median | 7 |
| <a id="wall-online-t67-n100-f66-library-aws-lc"></a>wall-online | 4.2 ms | 4.18 ms | 4.21 ms | median | 350 |
| <a id="wall-online-p90-t67-n100-f66-library-aws-lc"></a>wall-online-p90 | 4.36 ms | 4.18 ms | 4.75 ms | p90 | 350 |

<a id="t67-n100-f66-library-vector-messages-each"></a>

## t = 67, n = 100, f = 66, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-library-vector-messages-each"></a>verify-time | 1.19 ms | 1.19 ms | 1.2 ms | median | 124 |

<a id="t67-n100-f66-library-vector-messages-one"></a>

## t = 67, n = 100, f = 66, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-library-vector-messages-one"></a>verify-time | 1.18 ms | 1.18 ms | 1.19 ms | median | 248 |

<a id="t171-n256-f170-library-mldsa-keys-cached"></a>

## t = 171, n = 256, f = 170, library = mldsa, keys = cached

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-library-mldsa-keys-cached"></a>verify-time | 4.99 ms | 4.98 ms | 4.99 ms | median | 31 |

<a id="t171-n256-f170-library-vector-messages-each-keys-cached"></a>

## t = 171, n = 256, f = 170, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t171-n256-f170-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t171-n256-f170-library-vector-messages-each-keys-cached"></a>verify-bytes | 566 kB | 566 kB | 566 kB | mean | 1 |
| <a id="verify-time-t171-n256-f170-library-vector-messages-each-keys-cached"></a>verify-time | 851 µs | 847 µs | 854 µs | median | 248 |

<a id="t171-n256-f170-library-vector-messages-one-keys-cached"></a>

## t = 171, n = 256, f = 170, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t171-n256-f170-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t171-n256-f170-library-vector-messages-one-keys-cached"></a>verify-bytes | 566 kB | 566 kB | 566 kB | mean | 1 |
| <a id="verify-time-t171-n256-f170-library-vector-messages-one-keys-cached"></a>verify-time | 845 µs | 840 µs | 858 µs | median | 248 |

<a id="t171-n256-f170-library-aws-lc"></a>

## t = 171, n = 256, f = 170, library = aws-lc

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t171-n256-f170-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 2 |
| <a id="bytes-keygen-t171-n256-f170-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 2 |
| <a id="bytes-later-t171-n256-f170-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="bytes-online-t171-n256-f170-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t171-n256-f170-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t171-n256-f170-library-aws-lc"></a>coordinator-bytes-later | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="coordinator-bytes-online-t171-n256-f170-library-aws-lc"></a>coordinator-bytes-online | 5.47 kB | 5.47 kB | 5.47 kB | mean | 50 |
| <a id="cpu-coordinator-t171-n256-f170-library-aws-lc"></a>cpu-coordinator | 9.04 ms | 9.03 ms | 9.05 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t171-n256-f170-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 2 |
| <a id="cpu-coordinator-online-t171-n256-f170-library-aws-lc"></a>cpu-coordinator-online | 9.04 ms | 9.03 ms | 9.05 ms | median | 50 |
| <a id="cpu-party-mean-t171-n256-f170-library-aws-lc"></a>cpu-party-mean | 175 µs | 175 µs | 175 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t171-n256-f170-library-aws-lc"></a>cpu-party-mean-keygen | 59.8 µs | 57.5 µs | 62 µs | median | 2 |
| <a id="in-bytes-keygen-t171-n256-f170-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t171-n256-f170-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t171-n256-f170-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t171-n256-f170-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t171-n256-f170-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t171-n256-f170-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t171-n256-f170-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 2 |
| <a id="verify-bytes-t171-n256-f170-library-aws-lc"></a>verify-bytes | 566 kB | 566 kB | 566 kB | mean | 1 |
| <a id="verify-bytes-first-t171-n256-f170-library-aws-lc"></a>verify-bytes-first | 1.07 MB | 1.07 MB | 1.07 MB | mean | 1 |
| <a id="verify-time-t171-n256-f170-library-aws-lc"></a>verify-time | 8.88 ms | 8.87 ms | 8.9 ms | median | 31 |
| <a id="wall-t171-n256-f170-library-aws-lc"></a>wall | 9.75 ms | 9.74 ms | 9.77 ms | median | 50 |
| <a id="wall-first-t171-n256-f170-library-aws-lc"></a>wall-first | 10.1 ms | 9.94 ms | 10.3 ms | median | 2 |
| <a id="wall-keygen-t171-n256-f170-library-aws-lc"></a>wall-keygen | 124 µs | 124 µs | 125 µs | median | 2 |
| <a id="wall-online-t171-n256-f170-library-aws-lc"></a>wall-online | 9.75 ms | 9.74 ms | 9.77 ms | median | 50 |
| <a id="wall-online-p90-t171-n256-f170-library-aws-lc"></a>wall-online-p90 | 10 ms | 9.7 ms | 10.4 ms | p90 | 50 |

<a id="t171-n256-f170-library-vector-messages-each"></a>

## t = 171, n = 256, f = 170, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-library-vector-messages-each"></a>verify-time | 3.02 ms | 3.02 ms | 3.03 ms | median | 62 |

<a id="t171-n256-f170-library-vector-messages-one"></a>

## t = 171, n = 256, f = 170, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-library-vector-messages-one"></a>verify-time | 3.04 ms | 3.01 ms | 3.11 ms | median | 62 |

<a id="t683-n1024-f682-library-mldsa-keys-cached"></a>

## t = 683, n = 1024, f = 682, library = mldsa, keys = cached

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-library-mldsa-keys-cached"></a>verify-time | 20.1 ms | 20 ms | 20.2 ms | median | 31 |

<a id="t683-n1024-f682-library-vector-messages-each-keys-cached"></a>

## t = 683, n = 1024, f = 682, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t683-n1024-f682-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t683-n1024-f682-library-vector-messages-each-keys-cached"></a>verify-bytes | 2.26 MB | 2.26 MB | 2.26 MB | mean | 1 |
| <a id="verify-time-t683-n1024-f682-library-vector-messages-each-keys-cached"></a>verify-time | 3.44 ms | 3.42 ms | 3.44 ms | median | 62 |

<a id="t683-n1024-f682-library-vector-messages-one-keys-cached"></a>

## t = 683, n = 1024, f = 682, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t683-n1024-f682-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t683-n1024-f682-library-vector-messages-one-keys-cached"></a>verify-bytes | 2.26 MB | 2.26 MB | 2.26 MB | mean | 1 |
| <a id="verify-time-t683-n1024-f682-library-vector-messages-one-keys-cached"></a>verify-time | 3.39 ms | 3.39 ms | 3.44 ms | median | 62 |

<a id="t683-n1024-f682-library-aws-lc"></a>

## t = 683, n = 1024, f = 682, library = aws-lc

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t683-n1024-f682-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 2 |
| <a id="bytes-keygen-t683-n1024-f682-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 2 |
| <a id="bytes-later-t683-n1024-f682-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="bytes-online-t683-n1024-f682-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t683-n1024-f682-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t683-n1024-f682-library-aws-lc"></a>coordinator-bytes-later | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="coordinator-bytes-online-t683-n1024-f682-library-aws-lc"></a>coordinator-bytes-online | 21.9 kB | 21.9 kB | 21.9 kB | mean | 50 |
| <a id="cpu-coordinator-t683-n1024-f682-library-aws-lc"></a>cpu-coordinator | 36.4 ms | 36.4 ms | 36.4 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t683-n1024-f682-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 2 |
| <a id="cpu-coordinator-online-t683-n1024-f682-library-aws-lc"></a>cpu-coordinator-online | 36.4 ms | 36.4 ms | 36.4 ms | median | 50 |
| <a id="cpu-party-mean-t683-n1024-f682-library-aws-lc"></a>cpu-party-mean | 179 µs | 179 µs | 179 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t683-n1024-f682-library-aws-lc"></a>cpu-party-mean-keygen | 60.4 µs | 58.9 µs | 61.9 µs | median | 2 |
| <a id="in-bytes-keygen-t683-n1024-f682-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t683-n1024-f682-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t683-n1024-f682-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t683-n1024-f682-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t683-n1024-f682-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t683-n1024-f682-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t683-n1024-f682-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 2 |
| <a id="verify-bytes-t683-n1024-f682-library-aws-lc"></a>verify-bytes | 2.26 MB | 2.26 MB | 2.26 MB | mean | 1 |
| <a id="verify-bytes-first-t683-n1024-f682-library-aws-lc"></a>verify-bytes-first | 4.26 MB | 4.26 MB | 4.26 MB | mean | 1 |
| <a id="verify-time-t683-n1024-f682-library-aws-lc"></a>verify-time | 35.6 ms | 35.5 ms | 35.7 ms | median | 31 |
| <a id="wall-t683-n1024-f682-library-aws-lc"></a>wall | 37.3 ms | 37.3 ms | 37.3 ms | median | 50 |
| <a id="wall-first-t683-n1024-f682-library-aws-lc"></a>wall-first | 37.5 ms | 37.4 ms | 37.5 ms | median | 2 |
| <a id="wall-keygen-t683-n1024-f682-library-aws-lc"></a>wall-keygen | 233 µs | 199 µs | 268 µs | median | 2 |
| <a id="wall-online-t683-n1024-f682-library-aws-lc"></a>wall-online | 37.3 ms | 37.3 ms | 37.3 ms | median | 50 |
| <a id="wall-online-p90-t683-n1024-f682-library-aws-lc"></a>wall-online-p90 | 37.5 ms | 37.2 ms | 38.8 ms | p90 | 50 |

<a id="t683-n1024-f682-library-vector-messages-each"></a>

## t = 683, n = 1024, f = 682, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-library-vector-messages-each"></a>verify-time | 12.1 ms | 12 ms | 12.1 ms | median | 31 |

<a id="t683-n1024-f682-library-vector-messages-one"></a>

## t = 683, n = 1024, f = 682, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-library-vector-messages-one"></a>verify-time | 12.1 ms | 12 ms | 12.1 ms | median | 31 |

<a id="t4032-n4032-f4031-library-mldsa-keys-cached"></a>

## t = 4032, n = 4032, f = 4031, library = mldsa, keys = cached

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-library-mldsa-keys-cached"></a>verify-time | 130 ms | 130 ms | 130 ms | median | 31 |

<a id="t4032-n4032-f4031-library-vector-messages-each-keys-cached"></a>

## t = 4032, n = 4032, f = 4031, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t4032-n4032-f4031-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t4032-n4032-f4031-library-vector-messages-each-keys-cached"></a>verify-bytes | 13.3 MB | 13.3 MB | 13.3 MB | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-library-vector-messages-each-keys-cached"></a>verify-time | 22.3 ms | 22 ms | 22.5 ms | median | 31 |

<a id="t4032-n4032-f4031-library-vector-messages-one-keys-cached"></a>

## t = 4032, n = 4032, f = 4031, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t4032-n4032-f4031-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t4032-n4032-f4031-library-vector-messages-one-keys-cached"></a>verify-bytes | 13.3 MB | 13.3 MB | 13.3 MB | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-library-vector-messages-one-keys-cached"></a>verify-time | 22.4 ms | 22.2 ms | 22.6 ms | median | 31 |

<a id="t4032-n4032-f4031-library-aws-lc"></a>

## t = 4032, n = 4032, f = 4031, library = aws-lc

[Run 38](#run-38)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4032-n4032-f4031-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 2 |
| <a id="bytes-keygen-t4032-n4032-f4031-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 2 |
| <a id="bytes-later-t4032-n4032-f4031-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="bytes-online-t4032-n4032-f4031-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t4032-n4032-f4031-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t4032-n4032-f4031-library-aws-lc"></a>coordinator-bytes-later | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="coordinator-bytes-online-t4032-n4032-f4031-library-aws-lc"></a>coordinator-bytes-online | 129 kB | 129 kB | 129 kB | mean | 50 |
| <a id="cpu-coordinator-t4032-n4032-f4031-library-aws-lc"></a>cpu-coordinator | 215 ms | 215 ms | 215 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t4032-n4032-f4031-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 2 |
| <a id="cpu-coordinator-online-t4032-n4032-f4031-library-aws-lc"></a>cpu-coordinator-online | 215 ms | 215 ms | 215 ms | median | 50 |
| <a id="cpu-party-mean-t4032-n4032-f4031-library-aws-lc"></a>cpu-party-mean | 178 µs | 178 µs | 178 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t4032-n4032-f4031-library-aws-lc"></a>cpu-party-mean-keygen | 59.4 µs | 57.7 µs | 61.1 µs | median | 2 |
| <a id="in-bytes-keygen-t4032-n4032-f4031-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t4032-n4032-f4031-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t4032-n4032-f4031-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t4032-n4032-f4031-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t4032-n4032-f4031-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t4032-n4032-f4031-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t4032-n4032-f4031-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 2 |
| <a id="verify-bytes-t4032-n4032-f4031-library-aws-lc"></a>verify-bytes | 13.3 MB | 13.3 MB | 13.3 MB | mean | 1 |
| <a id="verify-bytes-first-t4032-n4032-f4031-library-aws-lc"></a>verify-bytes-first | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="verify-time-t4032-n4032-f4031-library-aws-lc"></a>verify-time | 211 ms | 211 ms | 212 ms | median | 31 |
| <a id="wall-t4032-n4032-f4031-library-aws-lc"></a>wall | 216 ms | 216 ms | 216 ms | median | 50 |
| <a id="wall-first-t4032-n4032-f4031-library-aws-lc"></a>wall-first | 217 ms | 216 ms | 218 ms | median | 2 |
| <a id="wall-keygen-t4032-n4032-f4031-library-aws-lc"></a>wall-keygen | 826 µs | 613 µs | 1.04 ms | median | 2 |
| <a id="wall-online-t4032-n4032-f4031-library-aws-lc"></a>wall-online | 216 ms | 216 ms | 216 ms | median | 50 |
| <a id="wall-online-p90-t4032-n4032-f4031-library-aws-lc"></a>wall-online-p90 | 216 ms | 216 ms | 221 ms | p90 | 50 |

<a id="t4032-n4032-f4031-library-vector-messages-each"></a>

## t = 4032, n = 4032, f = 4031, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-library-vector-messages-each"></a>verify-time | 71.4 ms | 71.3 ms | 71.5 ms | median | 31 |

<a id="t4032-n4032-f4031-library-vector-messages-one"></a>

## t = 4032, n = 4032, f = 4031, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-library-vector-messages-one"></a>verify-time | 72.2 ms | 71.8 ms | 72.4 ms | median | 31 |

<a id="t10923-n16128-f10922-library-mldsa-keys-cached"></a>

## t = 10923, n = 16128, f = 10922, library = mldsa, keys = cached

[Run 39](#run-39)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-library-mldsa-keys-cached"></a>verify-time | 350 ms | 350 ms | 350 ms | median | 31 |

<a id="t10923-n16128-f10922-library-vector-messages-each-keys-cached"></a>

## t = 10923, n = 16128, f = 10922, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t10923-n16128-f10922-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t10923-n16128-f10922-library-vector-messages-each-keys-cached"></a>verify-bytes | 36.1 MB | 36.1 MB | 36.1 MB | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-library-vector-messages-each-keys-cached"></a>verify-time | 62 ms | 61.7 ms | 62.2 ms | median | 31 |

<a id="t10923-n16128-f10922-library-vector-messages-one-keys-cached"></a>

## t = 10923, n = 16128, f = 10922, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t10923-n16128-f10922-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t10923-n16128-f10922-library-vector-messages-one-keys-cached"></a>verify-bytes | 36.1 MB | 36.1 MB | 36.1 MB | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-library-vector-messages-one-keys-cached"></a>verify-time | 61.1 ms | 60.9 ms | 61.6 ms | median | 31 |

<a id="t10923-n16128-f10922-library-aws-lc"></a>

## t = 10923, n = 16128, f = 10922, library = aws-lc

[Run 39](#run-39)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t10923-n16128-f10922-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 2 |
| <a id="bytes-keygen-t10923-n16128-f10922-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 2 |
| <a id="bytes-later-t10923-n16128-f10922-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="bytes-online-t10923-n16128-f10922-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t10923-n16128-f10922-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="coordinator-bytes-later-t10923-n16128-f10922-library-aws-lc"></a>coordinator-bytes-later | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="coordinator-bytes-online-t10923-n16128-f10922-library-aws-lc"></a>coordinator-bytes-online | 350 kB | 350 kB | 350 kB | mean | 50 |
| <a id="cpu-coordinator-t10923-n16128-f10922-library-aws-lc"></a>cpu-coordinator | 593 ms | 593 ms | 594 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t10923-n16128-f10922-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 2 |
| <a id="cpu-coordinator-online-t10923-n16128-f10922-library-aws-lc"></a>cpu-coordinator-online | 593 ms | 593 ms | 594 ms | median | 50 |
| <a id="cpu-party-mean-t10923-n16128-f10922-library-aws-lc"></a>cpu-party-mean | 176 µs | 176 µs | 176 µs | median | 50 |
| <a id="cpu-party-mean-keygen-t10923-n16128-f10922-library-aws-lc"></a>cpu-party-mean-keygen | 60.5 µs | 60.3 µs | 60.6 µs | median | 2 |
| <a id="in-bytes-keygen-t10923-n16128-f10922-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 2 |
| <a id="in-bytes-later-t10923-n16128-f10922-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 50 |
| <a id="in-bytes-online-t10923-n16128-f10922-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 50 |
| <a id="rounds-keygen-t10923-n16128-f10922-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-online-t10923-n16128-f10922-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-online-p90-t10923-n16128-f10922-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 50 |
| <a id="store-t10923-n16128-f10922-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 2 |
| <a id="verify-bytes-t10923-n16128-f10922-library-aws-lc"></a>verify-bytes | 36.1 MB | 36.1 MB | 36.1 MB | mean | 1 |
| <a id="verify-bytes-first-t10923-n16128-f10922-library-aws-lc"></a>verify-bytes-first | 67.6 MB | 67.6 MB | 67.6 MB | mean | 1 |
| <a id="verify-time-t10923-n16128-f10922-library-aws-lc"></a>verify-time | 570 ms | 570 ms | 571 ms | median | 31 |
| <a id="wall-t10923-n16128-f10922-library-aws-lc"></a>wall | 595 ms | 594 ms | 596 ms | median | 50 |
| <a id="wall-first-t10923-n16128-f10922-library-aws-lc"></a>wall-first | 599 ms | 597 ms | 602 ms | median | 2 |
| <a id="wall-keygen-t10923-n16128-f10922-library-aws-lc"></a>wall-keygen | 2.55 ms | 1.49 ms | 3.61 ms | median | 2 |
| <a id="wall-online-t10923-n16128-f10922-library-aws-lc"></a>wall-online | 595 ms | 594 ms | 596 ms | median | 50 |
| <a id="wall-online-p90-t10923-n16128-f10922-library-aws-lc"></a>wall-online-p90 | 596 ms | 594 ms | 616 ms | p90 | 50 |

<a id="t10923-n16128-f10922-library-vector-messages-each"></a>

## t = 10923, n = 16128, f = 10922, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-library-vector-messages-each"></a>verify-time | 197 ms | 197 ms | 198 ms | median | 31 |

<a id="t10923-n16128-f10922-library-vector-messages-one"></a>

## t = 10923, n = 16128, f = 10922, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-library-vector-messages-one"></a>verify-time | 198 ms | 197 ms | 198 ms | median | 31 |
