# Measured costs: list of T signatures

Each party signs separately under its own ML-DSA-65 key. See the [page](../../ideas/chain/vote-lists.md), [specification](../../specs/simplex-lists.md), [chain-scheme](../../commonware/scheme), [yardsticks](../../code/yardsticks), [chain-sim](../../commonware/sim), [chain-seeded](../../commonware/seeded), [aggregate-list](../../code/aggregate/list).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

Words in the settings: *signs*: the library that signs, where it is not the one that checks; *vector*: the check on vector kernels in code/aggregate/list, built for the processor as the aggregates are; *messages*: one for all signers, or one for each.

Costs of this design: *store-key*: one expanded key; *cpu-sign-vote*: two signatures and the signer's own check, on its key as the other rows hold it; *verify-time-known*: the check of a list whose votes were each checked before, which reads no key; *cpu-parse-key*: parsing a key, where the library expands it at each check.

This page has parts: 1, [2](list-certificate-2.md).

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh chain-scheme` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `1c7a04e568df` |  |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh yardsticks 2-of-3 3-of-5 7-of-10 17-of-25` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `3d415c4da0ff` |  |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh chain-sim group=table 17-of-25 7-of-10 3-of-4` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 3-of-4 7-of-10 17-of-25 25-of-37` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-5"></a>5 | `taskset -c 0-23 bash code/bench.sh chain-sim group=real 3-of-4 7-of-10` | measured, 24 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 3-of-4 7-of-10` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 17-of-25 3-of-4 7-of-10` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-3 bash code/bench.sh chain-seeded` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `a07d1bf9d660` (changed since) |  |
| <a id="run-10"></a>10 | `taskset -c 0-27 bash code/bench.sh chain-sim group=single 17-of-25` | measured, 28 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-11"></a>11 | `taskset -c 0-55 bash code/bench.sh chain-sim group=real 17-of-25` | measured, 56 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-12"></a>12 | `taskset -c 0-7 bash code/bench.sh chain-sim group=loss 17-of-25` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh chain-sim group=late 17-of-25 25-of-37` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh chain-sim group=stress 17-of-25 25-of-37` | measured, 8 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-15"></a>15 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 17-of-25` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-16"></a>16 | `taskset -c 0 bash code/bench.sh aggregate-list` | measured, 1 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `19fa8d898cd8` |  |

<a id="library-ml-dsa-keys-cached"></a>

## library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-library-ml-dsa-keys-cached"></a>cpu-verify | 105 µs | 105 µs | 105 µs | median | 1984 |

<a id="library-mldsa-keys-cached"></a>

## library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-library-mldsa-keys-cached"></a>cpu-verify | 28.2 µs | 28.2 µs | 28.3 µs | median | 7936 |

<a id="library-aws-lc-keys-parsed"></a>

## library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-library-aws-lc-keys-parsed"></a>cpu-verify | 50.6 µs | 50.6 µs | 50.8 µs | median | 3968 |

<a id="library-aws-lc"></a>

## library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-parse-key-library-aws-lc"></a>cpu-parse-key | 3.61 µs | 3.59 µs | 3.61 µs | median | 63488 |

<a id="library-ml-dsa"></a>

## library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-expand-key-library-ml-dsa"></a>cpu-expand-key | 96.6 µs | 96.6 µs | 96.7 µs | median | 1984 |
| <a id="cpu-sign-library-ml-dsa"></a>cpu-sign | 865 µs | 691 µs | 1.11 ms | median | 248 |

<a id="library-mldsa"></a>

## library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-expand-key-library-mldsa"></a>cpu-expand-key | 71.3 µs | 71.2 µs | 71.3 µs | median | 3968 |
| <a id="cpu-sign-library-mldsa"></a>cpu-sign | 277 µs | 238 µs | 303 µs | median | 992 |

<a id="t2-n3-f1-library-mldsa-keys-cached"></a>

## t = 2, n = 3, f = 1, library = mldsa, keys = cached

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t2-n3-f1-library-mldsa-keys-cached"></a>verify-time | 56.2 µs | 56.2 µs | 56.3 µs | median | 3968 |

<a id="t2-n3-f1-library-aws-lc"></a>

## t = 2, n = 3, f = 1, library = aws-lc

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 7 |
| <a id="bytes-keygen-t2-n3-f1-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 7 |
| <a id="bytes-later-t2-n3-f1-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="bytes-online-t2-n3-f1-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t2-n3-f1-library-aws-lc"></a>coordinator-bytes-later | 64 B | 64 B | 64 B | mean | 350 |
| <a id="coordinator-bytes-online-t2-n3-f1-library-aws-lc"></a>coordinator-bytes-online | 64 B | 64 B | 64 B | mean | 350 |
| <a id="cpu-coordinator-t2-n3-f1-library-aws-lc"></a>cpu-coordinator | 108 µs | 108 µs | 109 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 7 |
| <a id="cpu-coordinator-online-t2-n3-f1-library-aws-lc"></a>cpu-coordinator-online | 108 µs | 108 µs | 109 µs | median | 350 |
| <a id="cpu-party-t2-n3-f1-library-aws-lc"></a>cpu-party | 183 µs | 174 µs | 192 µs | median | 350 |
| <a id="cpu-party-keygen-t2-n3-f1-library-aws-lc"></a>cpu-party-keygen | 65.9 µs | 62.8 µs | 72.4 µs | median | 7 |
| <a id="cpu-party-mean-t2-n3-f1-library-aws-lc"></a>cpu-party-mean | 179 µs | 169 µs | 185 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-library-aws-lc"></a>cpu-party-mean-keygen | 58.4 µs | 57.5 µs | 61.9 µs | median | 7 |
| <a id="cpu-party-mean-online-t2-n3-f1-library-aws-lc"></a>cpu-party-mean-online | 179 µs | 169 µs | 185 µs | median | 350 |
| <a id="cpu-party-online-t2-n3-f1-library-aws-lc"></a>cpu-party-online | 183 µs | 174 µs | 192 µs | median | 350 |
| <a id="in-bytes-keygen-t2-n3-f1-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t2-n3-f1-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t2-n3-f1-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t2-n3-f1-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t2-n3-f1-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t2-n3-f1-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t2-n3-f1-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 7 |
| <a id="verify-bytes-t2-n3-f1-library-aws-lc"></a>verify-bytes | 6.62 kB | 6.62 kB | 6.62 kB | mean | 1 |
| <a id="verify-bytes-first-t2-n3-f1-library-aws-lc"></a>verify-bytes-first | 12.5 kB | 12.5 kB | 12.5 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-library-aws-lc"></a>verify-time | 103 µs | 103 µs | 103 µs | median | 1984 |
| <a id="wall-t2-n3-f1-library-aws-lc"></a>wall | 350 µs | 324 µs | 356 µs | median | 350 |
| <a id="wall-first-t2-n3-f1-library-aws-lc"></a>wall-first | 364 µs | 286 µs | 448 µs | median | 7 |
| <a id="wall-keygen-t2-n3-f1-library-aws-lc"></a>wall-keygen | 65.9 µs | 62.8 µs | 72.4 µs | median | 7 |
| <a id="wall-online-t2-n3-f1-library-aws-lc"></a>wall-online | 350 µs | 324 µs | 356 µs | median | 350 |
| <a id="wall-online-p90-t2-n3-f1-library-aws-lc"></a>wall-online-p90 | 498 µs | 314 µs | 806 µs | p90 | 350 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.8 | 9.8 | 9.8 | median | 294 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 33.4 | 33.3 | 33.4 | median | 294 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 80.9 kB | 80.9 kB | 80.9 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 856 B | 856 B | 857 B | median | 294 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 59.9 kB | 59.9 kB | 59.9 kB | median | 294 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 294 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.417 | 0.416 | 0.418 | median | 294 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 1.98 ms | 1.97 ms | 1.98 ms | median | 294 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.977 | 0.976 | 0.977 | median | 294 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 294 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 81.4 kB | 81.4 kB | 81.5 kB | median | 294 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 152 ms | 152 ms | 152 ms | median | 294 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 154 ms | 154 ms | 155 ms | median | 294 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.81 | 9.81 | 9.81 | median | 296 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 8.93 | 8.88 | 8.93 | median | 296 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 21.6 kB | 21.6 kB | 21.6 kB | median | 296 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 856 B | 856 B | 856 B | median | 296 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 530 B | 529 B | 530 B | median | 296 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 296 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.414 | 0.412 | 0.417 | median | 296 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 1.97 ms | 1.96 ms | 1.98 ms | median | 296 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.976 | 0.975 | 0.976 | median | 296 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 296 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 22.1 kB | 22.1 kB | 22.1 kB | median | 296 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 152 ms | 152 ms | 152 ms | median | 296 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 154 ms | 154 ms | 154 ms | median | 296 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.8 | 9.8 | 9.8 | median | 294 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 8.89 | 8.89 | 8.9 | median | 294 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 21.6 kB | 21.6 kB | 21.6 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 857 B | 857 B | 857 B | median | 294 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 529 B | 529 B | 529 B | median | 294 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 294 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.416 | 0.416 | 0.421 | median | 294 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.03 ms | 2.03 ms | 2.05 ms | median | 294 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.975 | 0.975 | 0.976 | median | 294 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 294 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 22.1 kB | 22.1 kB | 22.1 kB | median | 294 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 153 ms | 152 ms | 153 ms | median | 294 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 154 ms | 154 ms | 155 ms | median | 294 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9.53 | 9.52 | 9.54 | median | 286 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 2.03 | 2.03 | 2.03 | median | 286 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 155 kB | 155 kB | 155 kB | median | 286 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 75 kB | 74.9 kB | 75.2 kB | median | 286 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 59.9 kB | 59.8 kB | 59.9 kB | median | 286 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 286 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.563 | 0.551 | 0.58 | median | 286 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 3.6 ms | 3.37 ms | 3.64 ms | median | 286 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.982 | 0.982 | 0.983 | median | 286 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 286 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 156 kB | 155 kB | 156 kB | median | 286 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality | 156 ms | 155 ms | 156 ms | median | 286 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 158 ms | 157 ms | 158 ms | median | 286 |
| <a id="link-lateness-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 2.94 µs | 2.88 µs | 3.03 µs | median | 286 |
| <a id="pinned-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 286 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9.53 | 9.52 | 9.53 | median | 285 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 1.25 | 1.25 | 1.26 | median | 285 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 95.6 kB | 95.6 kB | 96 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 75 kB | 74.9 kB | 75.3 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 527 B | 527 B | 528 B | median | 285 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 20.1 kB | 20.1 kB | 20.2 kB | median | 285 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.569 | 0.563 | 0.579 | median | 285 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 3.43 ms | 3.37 ms | 3.6 ms | median | 285 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.982 | 0.982 | 0.982 | median | 285 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 285 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 96.1 kB | 96.1 kB | 96.5 kB | median | 285 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 156 ms | 155 ms | 156 ms | median | 285 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 285 |
| <a id="link-lateness-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 3.07 µs | 2.89 µs | 3.4 µs | median | 285 |
| <a id="pinned-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 285 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.6 | 9.59 | 9.6 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 2.02 | 2.02 | 2.02 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 155 kB | 155 kB | 155 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 75.1 kB | 75.1 kB | 75.1 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 59.9 kB | 59.9 kB | 59.9 kB | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.455 | 0.454 | 0.462 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 2.24 ms | 2.23 ms | 2.27 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.982 | 0.982 | 0.982 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 156 kB | 156 kB | 156 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 288 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.6 | 9.59 | 9.6 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 1.25 | 1.25 | 1.25 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 95.8 kB | 95.8 kB | 95.9 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 75.1 kB | 75.1 kB | 75.2 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 528 B | 528 B | 528 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.46 | 0.459 | 0.467 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 2.25 ms | 2.25 ms | 2.29 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.981 | 0.981 | 0.982 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 96.3 kB | 96.3 kB | 96.4 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 288 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.59 | 9.58 | 9.59 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 1.25 | 1.25 | 1.25 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 95.9 kB | 95.9 kB | 96 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 75.2 kB | 75.2 kB | 75.3 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 530 B | 529 B | 530 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.482 | 0.48 | 0.484 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.52 ms | 2.49 ms | 2.52 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.981 | 0.981 | 0.981 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 96.5 kB | 96.4 kB | 96.5 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 288 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 9.59 | 9.58 | 9.59 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 2.02 | 2.02 | 2.02 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 155 kB | 155 kB | 155 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 75.2 kB | 75.2 kB | 75.2 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 60 kB | 60 kB | 60 kB | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.464 | 0.463 | 0.47 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 2.39 ms | 2.38 ms | 2.42 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.982 | 0.982 | 0.982 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 156 kB | 156 kB | 156 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 288 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 9.58 | 9.58 | 9.59 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 1.25 | 1.24 | 1.25 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 95.8 kB | 95.4 kB | 95.9 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 75.1 kB | 74.8 kB | 75.2 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 529 B | 527 B | 529 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 20.2 kB | 20.1 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.461 | 0.455 | 0.471 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 2.38 ms | 2.34 ms | 2.42 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.981 | 0.981 | 0.981 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 96.3 kB | 95.9 kB | 96.4 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 156 ms | 156 ms | 157 ms | median | 288 |

<a id="t3-n4-f1-group-costs"></a>

## t = 3, n = 4, f = 1, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t3-n4-f1-group-costs"></a>cost-assemble | 1.87 µs | 1.87 µs | 1.87 µs | median | 1 |
| <a id="cost-check-t3-n4-f1-group-costs"></a>cost-check | 3.09 µs | 3.09 µs | 3.09 µs | median | 1 |
| <a id="cost-form-t3-n4-f1-group-costs"></a>cost-form | 2.58 µs | 2.58 µs | 2.58 µs | median | 1 |
| <a id="cost-form-vote-t3-n4-f1-group-costs"></a>cost-form-vote | 1.02 µs | 1.02 µs | 1.02 µs | median | 1 |
| <a id="cost-hash-t3-n4-f1-group-costs"></a>cost-hash | 2.11 ms | 2.11 ms | 2.11 ms | median | 1 |
| <a id="cost-later-check-t3-n4-f1-group-costs"></a>cost-later-check | 2.98 µs | 2.98 µs | 2.98 µs | median | 1 |
| <a id="cost-later-form-t3-n4-f1-group-costs"></a>cost-later-form | 2.73 µs | 2.73 µs | 2.73 µs | median | 1 |
| <a id="cost-later-form-vote-t3-n4-f1-group-costs"></a>cost-later-form-vote | 0.879 µs | 0.879 µs | 0.879 µs | median | 1 |
| <a id="cost-sign-t3-n4-f1-group-costs"></a>cost-sign | 3.04 µs | 3.04 µs | 3.04 µs | median | 1 |
| <a id="cost-single-t3-n4-f1-group-costs"></a>cost-single | 2.01 µs | 2.01 µs | 2.01 µs | median | 1 |
| <a id="cost-vote-t3-n4-f1-group-costs"></a>cost-vote | 1.04 µs | 1.04 µs | 1.04 µs | median | 1 |
| <a id="cost-votes-t3-n4-f1-group-costs"></a>cost-votes | 0.727 µs | 0.727 µs | 0.727 µs | median | 1 |

<a id="t3-n4-f1-library-ml-dsa-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-ml-dsa-keys-cached-threads1"></a>verify-time | 319 µs | 319 µs | 319 µs | median | 496 |
| <a id="wall-form-notarization-t3-n4-f1-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 320 µs | 319 µs | 320 µs | median | 496 |

<a id="t3-n4-f1-library-ml-dsa-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-ml-dsa-keys-cached-threads4"></a>verify-time | 126 µs | 125 µs | 128 µs | median | 1984 |
| <a id="wall-form-notarization-t3-n4-f1-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 128 µs | 127 µs | 130 µs | median | 1984 |

<a id="t3-n4-f1-library-ml-dsa-keys-cached"></a>

## t = 3, n = 4, f = 1, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 106 µs | 106 µs | 106 µs | median | 1984 |

<a id="t3-n4-f1-library-mldsa-keys-cached-threads1"></a>

## t = 3, n = 4, f = 1, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-mldsa-keys-cached-threads1"></a>verify-time | 87.6 µs | 87.5 µs | 87.6 µs | median | 1984 |
| <a id="wall-form-notarization-t3-n4-f1-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 89.1 µs | 88.9 µs | 89.2 µs | median | 1984 |

<a id="t3-n4-f1-library-mldsa-keys-cached-threads4"></a>

## t = 3, n = 4, f = 1, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-mldsa-keys-cached-threads4"></a>verify-time | 48.8 µs | 48.5 µs | 49 µs | median | 3968 |
| <a id="wall-form-notarization-t3-n4-f1-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 50.2 µs | 49.8 µs | 50.5 µs | median | 3968 |

<a id="t3-n4-f1-library-mldsa-keys-cached"></a>

## t = 3, n = 4, f = 1, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.2 µs | 29.2 µs | 29.2 µs | median | 7936 |

<a id="t3-n4-f1-variant-simplex-keys-cached"></a>

## t = 3, n = 4, f = 1, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t3-n4-f1-variant-simplex-keys-cached"></a>cpu-form-finalization | 90.7 µs | 89.8 µs | 102 µs | median | 31 |
| <a id="cpu-form-notarization-t3-n4-f1-variant-simplex-keys-cached"></a>cpu-form-notarization | 90 µs | 89.8 µs | 90.8 µs | median | 31 |
| <a id="cpu-view-t3-n4-f1-variant-simplex-keys-cached"></a>cpu-view | 1.5 ms | 1.28 ms | 1.77 ms | median | 31 |
| <a id="verify-time-t3-n4-f1-variant-simplex-keys-cached"></a>verify-time | 86.4 µs | 86.1 µs | 87 µs | median | 31 |

<a id="t3-n4-f1-library-aws-lc-keys-parsed-threads1"></a>

## t = 3, n = 4, f = 1, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-aws-lc-keys-parsed-threads1"></a>verify-time | 156 µs | 156 µs | 156 µs | median | 1984 |
| <a id="wall-form-notarization-t3-n4-f1-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 157 µs | 157 µs | 158 µs | median | 992 |

<a id="t3-n4-f1-library-aws-lc-keys-parsed-threads4"></a>

## t = 3, n = 4, f = 1, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n4-f1-library-aws-lc-keys-parsed-threads4"></a>verify-time | 73 µs | 72.6 µs | 73.3 µs | median | 3968 |
| <a id="wall-form-notarization-t3-n4-f1-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 75 µs | 74.8 µs | 75.3 µs | median | 3968 |

<a id="t3-n4-f1-library-aws-lc-keys-parsed"></a>

## t = 3, n = 4, f = 1, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t3-n4-f1-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52 µs | 51.9 µs | 52.2 µs | median | 3968 |

<a id="t3-n4-f1-library-aws-lc-signs-mldsa"></a>

## t = 3, n = 4, f = 1, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t3-n4-f1-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 577 µs | 534 µs | 681 µs | median | 496 |

<a id="t3-n4-f1-library-aws-lc"></a>

## t = 3, n = 4, f = 1, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-aws-lc"></a>cert-bytes | 9.93 kB | 9.93 kB | 9.93 kB | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-aws-lc"></a>cpu-assemble | 0.47 µs | 0.469 µs | 0.47 µs | median | 507904 |
| <a id="verify-time-known-t3-n4-f1-library-aws-lc"></a>verify-time-known | 1.15 µs | 1.15 µs | 1.15 µs | median | 253952 |
| <a id="vote-bytes-t3-n4-f1-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t3-n4-f1-library-ml-dsa"></a>

## t = 3, n = 4, f = 1, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-ml-dsa"></a>cert-bytes | 9.93 kB | 9.93 kB | 9.93 kB | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-ml-dsa"></a>cpu-assemble | 0.462 µs | 0.461 µs | 0.462 µs | median | 507904 |
| <a id="cpu-sign-vote-t3-n4-f1-library-ml-dsa"></a>cpu-sign-vote | 1.49 ms | 973 µs | 2 ms | median | 62 |
| <a id="verify-time-known-t3-n4-f1-library-ml-dsa"></a>verify-time-known | 1.17 µs | 1.17 µs | 1.17 µs | median | 253952 |
| <a id="vote-bytes-t3-n4-f1-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t3-n4-f1-library-mldsa"></a>

## t = 3, n = 4, f = 1, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-library-mldsa"></a>cert-bytes | 9.93 kB | 9.93 kB | 9.93 kB | mean | 1 |
| <a id="cpu-assemble-t3-n4-f1-library-mldsa"></a>cpu-assemble | 0.437 µs | 0.436 µs | 0.437 µs | median | 507904 |
| <a id="cpu-sign-vote-t3-n4-f1-library-mldsa"></a>cpu-sign-vote | 543 µs | 505 µs | 650 µs | median | 496 |
| <a id="verify-time-known-t3-n4-f1-library-mldsa"></a>verify-time-known | 1.14 µs | 1.14 µs | 1.14 µs | median | 253952 |
| <a id="vote-bytes-t3-n4-f1-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t3-n4-f1-variant-simplex"></a>

## t = 3, n = 4, f = 1, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t3-n4-f1-variant-simplex"></a>cert-bytes | 9.93 kB | 9.93 kB | 9.93 kB | mean | 1 |
| <a id="cpu-sign-vote-t3-n4-f1-variant-simplex"></a>cpu-sign-vote | 593 µs | 463 µs | 861 µs | median | 186 |
| <a id="vote-bytes-t3-n4-f1-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t3-n5-f2-library-mldsa-keys-cached"></a>

## t = 3, n = 5, f = 2, library = mldsa, keys = cached

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t3-n5-f2-library-mldsa-keys-cached"></a>verify-time | 84.2 µs | 84.1 µs | 84.3 µs | median | 1984 |

<a id="t3-n5-f2-library-aws-lc"></a>

## t = 3, n = 5, f = 2, library = aws-lc

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 7 |
| <a id="bytes-keygen-t3-n5-f2-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 7 |
| <a id="bytes-later-t3-n5-f2-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="bytes-online-t3-n5-f2-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t3-n5-f2-library-aws-lc"></a>coordinator-bytes-later | 96 B | 96 B | 96 B | mean | 350 |
| <a id="coordinator-bytes-online-t3-n5-f2-library-aws-lc"></a>coordinator-bytes-online | 96 B | 96 B | 96 B | mean | 350 |
| <a id="cpu-coordinator-t3-n5-f2-library-aws-lc"></a>cpu-coordinator | 162 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-library-aws-lc"></a>cpu-coordinator-online | 162 µs | 162 µs | 163 µs | median | 350 |
| <a id="cpu-party-t3-n5-f2-library-aws-lc"></a>cpu-party | 189 µs | 185 µs | 202 µs | median | 350 |
| <a id="cpu-party-keygen-t3-n5-f2-library-aws-lc"></a>cpu-party-keygen | 68.1 µs | 65.6 µs | 75.9 µs | median | 7 |
| <a id="cpu-party-mean-t3-n5-f2-library-aws-lc"></a>cpu-party-mean | 176 µs | 172 µs | 182 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-library-aws-lc"></a>cpu-party-mean-keygen | 58.3 µs | 57.1 µs | 59.9 µs | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-library-aws-lc"></a>cpu-party-mean-online | 176 µs | 172 µs | 182 µs | median | 350 |
| <a id="cpu-party-online-t3-n5-f2-library-aws-lc"></a>cpu-party-online | 189 µs | 185 µs | 202 µs | median | 350 |
| <a id="in-bytes-keygen-t3-n5-f2-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t3-n5-f2-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t3-n5-f2-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t3-n5-f2-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t3-n5-f2-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t3-n5-f2-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t3-n5-f2-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 7 |
| <a id="verify-bytes-t3-n5-f2-library-aws-lc"></a>verify-bytes | 9.93 kB | 9.93 kB | 9.93 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-library-aws-lc"></a>verify-bytes-first | 19.7 kB | 19.7 kB | 19.7 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-library-aws-lc"></a>verify-time | 155 µs | 154 µs | 155 µs | median | 1984 |
| <a id="wall-t3-n5-f2-library-aws-lc"></a>wall | 440 µs | 429 µs | 449 µs | median | 350 |
| <a id="wall-first-t3-n5-f2-library-aws-lc"></a>wall-first | 470 µs | 394 µs | 530 µs | median | 7 |
| <a id="wall-keygen-t3-n5-f2-library-aws-lc"></a>wall-keygen | 68.1 µs | 65.6 µs | 75.9 µs | median | 7 |
| <a id="wall-online-t3-n5-f2-library-aws-lc"></a>wall-online | 440 µs | 429 µs | 449 µs | median | 350 |
| <a id="wall-online-p90-t3-n5-f2-library-aws-lc"></a>wall-online-p90 | 603 µs | 404 µs | 1.23 ms | p90 | 350 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.57 | 9.57 | 9.57 | median | 286 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 82.9 | 82.9 | 83 | median | 286 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 478 kB | 478 kB | 479 kB | median | 286 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.03 kB | 1.03 kB | 1.03 kB | median | 286 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 417 kB | 417 kB | 417 kB | median | 286 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 60.4 kB | 60.4 kB | 60.4 kB | median | 286 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.466 | 0.464 | 0.468 | median | 286 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 3.2 ms | 3.19 ms | 3.22 ms | median | 286 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.98 | 0.98 | 0.98 | median | 286 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 286 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 480 kB | 480 kB | 480 kB | median | 286 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 157 ms | 157 ms | 157 ms | median | 286 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 286 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.73 | 9.73 | 9.73 | median | 293 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 10.9 | 10.9 | 11 | median | 293 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 63.2 kB | 63.1 kB | 63.2 kB | median | 293 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.02 kB | 1.02 kB | 1.02 kB | median | 293 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 1.6 kB | 1.6 kB | 1.6 kB | median | 293 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 60.6 kB | 60.5 kB | 60.6 kB | median | 293 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.416 | 0.416 | 0.418 | median | 293 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 2.86 ms | 2.86 ms | 2.87 ms | median | 293 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.959 | 0.959 | 0.96 | median | 293 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.03 | 1.03 | 1.04 | median | 293 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 64.7 kB | 64.6 kB | 64.7 kB | median | 293 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 153 ms | 153 ms | 153 ms | median | 293 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 155 ms | 155 ms | 155 ms | median | 293 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.72 | 9.72 | 9.73 | median | 291 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 11 | 11 | 11 | median | 291 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 63.3 kB | 63.2 kB | 63.3 kB | median | 291 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.04 kB | 1.03 kB | 1.04 kB | median | 291 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 1.61 kB | 1.61 kB | 1.61 kB | median | 291 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 60.7 kB | 60.6 kB | 60.7 kB | median | 291 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.408 | 0.406 | 0.412 | median | 291 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.81 ms | 2.79 ms | 2.84 ms | median | 291 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.96 | 0.959 | 0.96 | median | 291 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 291 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 64.8 kB | 64.7 kB | 64.8 kB | median | 291 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 154 ms | 153 ms | 154 ms | median | 291 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 156 ms | 155 ms | 156 ms | median | 291 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 8.96 | 8.95 | 8.96 | median | 269 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 5.97 | 5.96 | 6 | median | 269 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 571 kB | 568 kB | 571 kB | median | 269 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 90.5 kB | 90.1 kB | 90.5 kB | median | 269 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 420 kB | 418 kB | 420 kB | median | 269 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 60.5 kB | 60.5 kB | 60.5 kB | median | 269 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.655 | 0.637 | 0.66 | median | 269 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 5.58 ms | 5.54 ms | 5.61 ms | median | 269 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.988 | 0.987 | 0.988 | median | 269 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1 | 1 | 1.01 | median | 269 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 572 kB | 570 kB | 572 kB | median | 269 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality | 164 ms | 164 ms | 164 ms | median | 269 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 165 ms | 165 ms | 165 ms | median | 269 |
| <a id="link-lateness-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 3.02 µs | 3.02 µs | 3.05 µs | median | 269 |
| <a id="pinned-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 269 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9 | 8.99 | 9 | median | 270 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 1.61 | 1.6 | 1.61 | median | 270 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 152 kB | 152 kB | 153 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 90.2 kB | 90.2 kB | 90.6 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 1.6 kB | 1.6 kB | 1.6 kB | median | 270 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 60.6 kB | 60.6 kB | 60.6 kB | median | 270 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.59 | 0.562 | 0.598 | median | 270 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 4.99 ms | 4.93 ms | 5.01 ms | median | 270 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.978 | 0.976 | 0.979 | median | 270 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 270 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 270 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 162 ms | 162 ms | 162 ms | median | 270 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 164 ms | 164 ms | 164 ms | median | 270 |
| <a id="link-lateness-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 2.9 µs | 2.78 µs | 2.92 µs | median | 270 |
| <a id="pinned-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 270 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9 | 9 | 9 | median | 270 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 5.96 | 5.95 | 5.97 | median | 270 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 568 kB | 567 kB | 568 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 90.1 kB | 89.6 kB | 90.1 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 418 kB | 417 kB | 418 kB | median | 270 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 60.5 kB | 60.4 kB | 60.5 kB | median | 270 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.502 | 0.5 | 0.502 | median | 270 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 3.57 ms | 3.56 ms | 3.58 ms | median | 270 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.99 | 0.99 | 0.99 | median | 270 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1 | 1 | 1 | median | 270 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 570 kB | 568 kB | 570 kB | median | 270 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 163 ms | 163 ms | 163 ms | median | 270 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 164 ms | 164 ms | 164 ms | median | 270 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.1 | 9.09 | 9.1 | median | 273 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 1.6 | 1.6 | 1.6 | median | 273 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 152 kB | 152 kB | 152 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 90.2 kB | 90.2 kB | 90.2 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 1.6 kB | 1.6 kB | 1.6 kB | median | 273 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 60.5 kB | 60.5 kB | 60.6 kB | median | 273 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.447 | 0.445 | 0.448 | median | 273 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 3.18 ms | 3.17 ms | 3.19 ms | median | 273 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.974 | 0.974 | 0.975 | median | 273 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 273 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 273 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 160 ms | 160 ms | 161 ms | median | 273 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 161 ms | 161 ms | 161 ms | median | 273 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.08 | 9.08 | 9.08 | median | 273 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 1.6 | 1.6 | 1.6 | median | 273 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 153 kB | 153 kB | 153 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 90.4 kB | 90.3 kB | 90.4 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 1.61 kB | 1.61 kB | 1.61 kB | median | 273 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 60.7 kB | 60.6 kB | 60.7 kB | median | 273 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.455 | 0.454 | 0.458 | median | 273 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 3.32 ms | 3.32 ms | 3.35 ms | median | 273 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.975 | 0.975 | 0.975 | median | 273 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.01 | 1.01 | 1.02 | median | 273 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 273 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 161 ms | 161 ms | 161 ms | median | 273 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 273 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 8.99 | 8.99 | 9 | median | 270 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 5.93 | 5.93 | 5.95 | median | 270 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 566 kB | 566 kB | 568 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 90.1 kB | 89.7 kB | 90.2 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 416 kB | 416 kB | 417 kB | median | 270 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 60.3 kB | 60.2 kB | 60.3 kB | median | 270 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.499 | 0.498 | 0.501 | median | 270 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 3.61 ms | 3.6 ms | 3.62 ms | median | 270 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.989 | 0.989 | 0.989 | median | 270 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 270 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 568 kB | 567 kB | 569 kB | median | 270 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 163 ms | 163 ms | 163 ms | median | 270 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 164 ms | 164 ms | 164 ms | median | 270 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 9.08 | 9.08 | 9.08 | median | 273 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 1.6 | 1.6 | 1.6 | median | 273 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 153 kB | 153 kB | 153 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 90.3 kB | 90.3 kB | 90.3 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 1.61 kB | 1.6 kB | 1.61 kB | median | 273 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 60.6 kB | 60.6 kB | 60.6 kB | median | 273 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.448 | 0.448 | 0.451 | median | 273 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 3.25 ms | 3.25 ms | 3.26 ms | median | 273 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.974 | 0.974 | 0.974 | median | 273 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 273 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 273 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 161 ms | 161 ms | 161 ms | median | 273 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 273 |

<a id="t7-n10-f3-group-costs"></a>

## t = 7, n = 10, f = 3, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t7-n10-f3-group-costs"></a>cost-assemble | 3.28 µs | 3.28 µs | 3.28 µs | median | 1 |
| <a id="cost-check-t7-n10-f3-group-costs"></a>cost-check | 9.38 µs | 9.38 µs | 9.38 µs | median | 1 |
| <a id="cost-form-t7-n10-f3-group-costs"></a>cost-form | 4.94 µs | 4.94 µs | 4.94 µs | median | 1 |
| <a id="cost-form-vote-t7-n10-f3-group-costs"></a>cost-form-vote | 1.64 µs | 1.64 µs | 1.64 µs | median | 1 |
| <a id="cost-hash-t7-n10-f3-group-costs"></a>cost-hash | 2.03 ms | 2.03 ms | 2.03 ms | median | 1 |
| <a id="cost-later-check-t7-n10-f3-group-costs"></a>cost-later-check | 8.92 µs | 8.92 µs | 8.92 µs | median | 1 |
| <a id="cost-later-form-t7-n10-f3-group-costs"></a>cost-later-form | 4.42 µs | 4.42 µs | 4.42 µs | median | 1 |
| <a id="cost-later-form-vote-t7-n10-f3-group-costs"></a>cost-later-form-vote | 1.39 µs | 1.39 µs | 1.39 µs | median | 1 |
| <a id="cost-sign-t7-n10-f3-group-costs"></a>cost-sign | 3 µs | 3 µs | 3 µs | median | 1 |
| <a id="cost-single-t7-n10-f3-group-costs"></a>cost-single | 1.83 µs | 1.83 µs | 1.83 µs | median | 1 |
| <a id="cost-vote-t7-n10-f3-group-costs"></a>cost-vote | 1.61 µs | 1.61 µs | 1.61 µs | median | 1 |
| <a id="cost-votes-t7-n10-f3-group-costs"></a>cost-votes | 0.356 µs | 0.356 µs | 0.356 µs | median | 1 |

<a id="t7-n10-f3-library-ml-dsa-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-ml-dsa-keys-cached-threads1"></a>verify-time | 746 µs | 746 µs | 747 µs | median | 248 |
| <a id="wall-form-notarization-t7-n10-f3-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 747 µs | 746 µs | 747 µs | median | 248 |

<a id="t7-n10-f3-library-ml-dsa-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-ml-dsa-keys-cached-threads4"></a>verify-time | 239 µs | 238 µs | 240 µs | median | 992 |
| <a id="wall-form-notarization-t7-n10-f3-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 243 µs | 243 µs | 244 µs | median | 992 |

<a id="t7-n10-f3-library-ml-dsa-keys-cached"></a>

## t = 7, n = 10, f = 3, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 106 µs | 106 µs | 107 µs | median | 1984 |

<a id="t7-n10-f3-library-mldsa-keys-cached-threads1"></a>

## t = 7, n = 10, f = 3, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-mldsa-keys-cached-threads1"></a>verify-time | 204 µs | 204 µs | 204 µs | median | 992 |
| <a id="wall-form-notarization-t7-n10-f3-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 208 µs | 208 µs | 208 µs | median | 992 |

<a id="t7-n10-f3-library-mldsa-keys-cached-threads4"></a>

## t = 7, n = 10, f = 3, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-mldsa-keys-cached-threads4"></a>verify-time | 82.9 µs | 82.2 µs | 84.9 µs | median | 1984 |
| <a id="wall-form-notarization-t7-n10-f3-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 86.8 µs | 86.1 µs | 87.9 µs | median | 1984 |

<a id="t7-n10-f3-library-mldsa-keys-cached"></a>

## t = 7, n = 10, f = 3, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.3 µs | 29.2 µs | 29.3 µs | median | 7936 |

<a id="t7-n10-f3-variant-simplex-keys-cached"></a>

## t = 7, n = 10, f = 3, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t7-n10-f3-variant-simplex-keys-cached"></a>cpu-form-finalization | 212 µs | 211 µs | 234 µs | median | 31 |
| <a id="cpu-form-notarization-t7-n10-f3-variant-simplex-keys-cached"></a>cpu-form-notarization | 211 µs | 210 µs | 214 µs | median | 31 |
| <a id="cpu-view-t7-n10-f3-variant-simplex-keys-cached"></a>cpu-view | 1.62 ms | 1.47 ms | 1.75 ms | median | 31 |
| <a id="verify-time-t7-n10-f3-variant-simplex-keys-cached"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 31 |

<a id="t7-n10-f3-library-aws-lc-keys-parsed-threads1"></a>

## t = 7, n = 10, f = 3, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-aws-lc-keys-parsed-threads1"></a>verify-time | 364 µs | 364 µs | 365 µs | median | 496 |
| <a id="wall-form-notarization-t7-n10-f3-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 367 µs | 366 µs | 367 µs | median | 496 |

<a id="t7-n10-f3-library-aws-lc-keys-parsed-threads4"></a>

## t = 7, n = 10, f = 3, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f3-library-aws-lc-keys-parsed-threads4"></a>verify-time | 129 µs | 127 µs | 131 µs | median | 1984 |
| <a id="wall-form-notarization-t7-n10-f3-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 132 µs | 131 µs | 134 µs | median | 1984 |

<a id="t7-n10-f3-library-aws-lc-keys-parsed"></a>

## t = 7, n = 10, f = 3, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t7-n10-f3-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52.1 µs | 52 µs | 52.2 µs | median | 3968 |

<a id="t7-n10-f3-library-aws-lc-signs-mldsa"></a>

## t = 7, n = 10, f = 3, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t7-n10-f3-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 579 µs | 537 µs | 671 µs | median | 496 |

<a id="t7-n10-f3-library-aws-lc"></a>

## t = 7, n = 10, f = 3, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-aws-lc"></a>cert-bytes | 23.2 kB | 23.2 kB | 23.2 kB | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-aws-lc"></a>cpu-assemble | 1.43 µs | 1.43 µs | 1.43 µs | median | 126976 |
| <a id="verify-time-known-t7-n10-f3-library-aws-lc"></a>verify-time-known | 2.65 µs | 2.64 µs | 2.65 µs | median | 63488 |
| <a id="vote-bytes-t7-n10-f3-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t7-n10-f3-library-ml-dsa"></a>

## t = 7, n = 10, f = 3, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-ml-dsa"></a>cert-bytes | 23.2 kB | 23.2 kB | 23.2 kB | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-ml-dsa"></a>cpu-assemble | 1.42 µs | 1.42 µs | 1.42 µs | median | 126976 |
| <a id="cpu-sign-vote-t7-n10-f3-library-ml-dsa"></a>cpu-sign-vote | 1.67 ms | 978 µs | 2.52 ms | median | 31 |
| <a id="verify-time-known-t7-n10-f3-library-ml-dsa"></a>verify-time-known | 2.72 µs | 2.72 µs | 2.73 µs | median | 63488 |
| <a id="vote-bytes-t7-n10-f3-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t7-n10-f3-library-mldsa"></a>

## t = 7, n = 10, f = 3, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-library-mldsa"></a>cert-bytes | 23.2 kB | 23.2 kB | 23.2 kB | mean | 1 |
| <a id="cpu-assemble-t7-n10-f3-library-mldsa"></a>cpu-assemble | 1.41 µs | 1.41 µs | 1.41 µs | median | 126976 |
| <a id="cpu-sign-vote-t7-n10-f3-library-mldsa"></a>cpu-sign-vote | 547 µs | 505 µs | 637 µs | median | 496 |
| <a id="verify-time-known-t7-n10-f3-library-mldsa"></a>verify-time-known | 2.62 µs | 2.62 µs | 2.64 µs | median | 63488 |
| <a id="vote-bytes-t7-n10-f3-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t7-n10-f3-variant-simplex"></a>

## t = 7, n = 10, f = 3, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t7-n10-f3-variant-simplex"></a>cert-bytes | 23.2 kB | 23.2 kB | 23.2 kB | mean | 1 |
| <a id="cpu-sign-vote-t7-n10-f3-variant-simplex"></a>cpu-sign-vote | 565 µs | 485 µs | 710 µs | median | 434 |
| <a id="vote-bytes-t7-n10-f3-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t7-n10-f6-library-mldsa-keys-cached"></a>

## t = 7, n = 10, f = 6, library = mldsa, keys = cached

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t7-n10-f6-library-mldsa-keys-cached"></a>verify-time | 197 µs | 197 µs | 197 µs | median | 992 |

<a id="t7-n10-f6-library-aws-lc"></a>

## t = 7, n = 10, f = 6, library = aws-lc

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 7 |
| <a id="bytes-keygen-t7-n10-f6-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 7 |
| <a id="bytes-later-t7-n10-f6-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="bytes-online-t7-n10-f6-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t7-n10-f6-library-aws-lc"></a>coordinator-bytes-later | 224 B | 224 B | 224 B | mean | 350 |
| <a id="coordinator-bytes-online-t7-n10-f6-library-aws-lc"></a>coordinator-bytes-online | 224 B | 224 B | 224 B | mean | 350 |
| <a id="cpu-coordinator-t7-n10-f6-library-aws-lc"></a>cpu-coordinator | 376 µs | 376 µs | 378 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 7 |
| <a id="cpu-coordinator-online-t7-n10-f6-library-aws-lc"></a>cpu-coordinator-online | 376 µs | 376 µs | 378 µs | median | 350 |
| <a id="cpu-party-t7-n10-f6-library-aws-lc"></a>cpu-party | 200 µs | 198 µs | 214 µs | median | 350 |
| <a id="cpu-party-keygen-t7-n10-f6-library-aws-lc"></a>cpu-party-keygen | 68.6 µs | 68 µs | 69.6 µs | median | 7 |
| <a id="cpu-party-mean-t7-n10-f6-library-aws-lc"></a>cpu-party-mean | 178 µs | 176 µs | 181 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-library-aws-lc"></a>cpu-party-mean-keygen | 57.4 µs | 56.7 µs | 57.9 µs | median | 7 |
| <a id="cpu-party-mean-online-t7-n10-f6-library-aws-lc"></a>cpu-party-mean-online | 178 µs | 176 µs | 181 µs | median | 350 |
| <a id="cpu-party-online-t7-n10-f6-library-aws-lc"></a>cpu-party-online | 200 µs | 198 µs | 214 µs | median | 350 |
| <a id="in-bytes-keygen-t7-n10-f6-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t7-n10-f6-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t7-n10-f6-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t7-n10-f6-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t7-n10-f6-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t7-n10-f6-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t7-n10-f6-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 7 |
| <a id="verify-bytes-t7-n10-f6-library-aws-lc"></a>verify-bytes | 23.2 kB | 23.2 kB | 23.2 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-library-aws-lc"></a>verify-bytes-first | 42.7 kB | 42.7 kB | 42.7 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-library-aws-lc"></a>verify-time | 361 µs | 361 µs | 362 µs | median | 496 |
| <a id="wall-t7-n10-f6-library-aws-lc"></a>wall | 746 µs | 736 µs | 758 µs | median | 350 |
| <a id="wall-first-t7-n10-f6-library-aws-lc"></a>wall-first | 677 µs | 656 µs | 699 µs | median | 7 |
| <a id="wall-keygen-t7-n10-f6-library-aws-lc"></a>wall-keygen | 68.6 µs | 68 µs | 69.6 µs | median | 7 |
| <a id="wall-online-t7-n10-f6-library-aws-lc"></a>wall-online | 746 µs | 736 µs | 758 µs | median | 350 |
| <a id="wall-online-p90-t7-n10-f6-library-aws-lc"></a>wall-online-p90 | 950 µs | 723 µs | 1.32 ms | p90 | 350 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = real, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>block-rate | 8.02 | 8.02 | 8.04 | median | 242 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes | 208 | 207 | 208 | median | 242 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block | 2.86 MB | 2.86 MB | 2.87 MB | median | 242 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 242 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 242 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 242 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu | 0.684 | 0.683 | 0.686 | median | 242 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu-block | 8.5 ms | 8.46 ms | 8.58 ms | median | 242 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-latency | 1.11 | 1.11 | 1.11 | median | 242 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-rate | 0.904 | 0.903 | 0.906 | median | 242 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-wire-block | 2.87 MB | 2.86 MB | 2.87 MB | median | 242 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>finality | 186 ms | 186 ms | 186 ms | median | 242 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>finality-p99 | 190 ms | 190 ms | 190 ms | median | 242 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>link-lateness | 3.42 µs | 3.32 µs | 3.51 µs | median | 242 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>pinned | 1 | 1 | 1 | median | 242 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = real, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>block-rate | 9.54 | 9.53 | 9.54 | median | 285 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes | 12.1 | 12.1 | 12.1 | median | 285 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block | 166 kB | 166 kB | 167 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.1 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-certificates | 4.35 kB | 4.35 kB | 4.36 kB | median | 285 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 285 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu | 0.396 | 0.395 | 0.4 | median | 285 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu-block | 4.98 ms | 4.92 ms | 5 ms | median | 285 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-latency | 0.926 | 0.926 | 0.927 | median | 285 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 285 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-wire-block | 170 kB | 170 kB | 170 kB | median | 285 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>finality | 156 ms | 156 ms | 156 ms | median | 285 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 285 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>link-lateness | 5.02 µs | 4.93 µs | 5.04 µs | median | 285 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>pinned | 1 | 1 | 1 | median | 285 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 8.09 | 8.09 | 8.09 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 208 | 208 | 208 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 2.87 MB | 2.87 MB | 2.87 MB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.871 | 0.849 | 0.873 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 11.6 ms | 11.3 ms | 11.6 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 1.11 | 1.1 | 1.11 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 0.907 | 0.906 | 0.908 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 2.87 MB | 2.87 MB | 2.87 MB | median | 243 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality | 185 ms | 185 ms | 186 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 188 ms | 188 ms | 188 ms | median | 243 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 5.54 µs | 5.42 µs | 5.75 µs | median | 243 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 243 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9.54 | 9.54 | 9.55 | median | 285 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 12.1 | 12.1 | 12.1 | median | 285 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 285 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 285 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.479 | 0.473 | 0.485 | median | 285 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 6.38 ms | 6.28 ms | 6.44 ms | median | 285 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.927 | 0.926 | 0.927 | median | 285 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 285 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 285 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 155 ms | 155 ms | 156 ms | median | 285 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 285 |
| <a id="link-lateness-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 15.1 µs | 14.3 µs | 15.3 µs | median | 285 |
| <a id="pinned-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 285 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>block-rate | 8.03 | 8.03 | 8.03 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes | 208 | 208 | 208 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block | 2.87 MB | 2.87 MB | 2.87 MB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu | 0.615 | 0.615 | 0.616 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu-block | 7.65 ms | 7.65 ms | 7.66 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-latency | 1.11 | 1.11 | 1.11 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-rate | 0.9 | 0.899 | 0.9 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-wire-block | 2.88 MB | 2.88 MB | 2.88 MB | median | 243 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>finality | 186 ms | 186 ms | 186 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>finality-p99 | 188 ms | 188 ms | 188 ms | median | 243 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = table, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>block-rate | 9.59 | 9.59 | 9.59 | median | 288 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes | 12.1 | 12.1 | 12.1 | median | 288 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 288 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 288 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu | 0.397 | 0.396 | 0.398 | median | 288 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu-block | 4.94 ms | 4.92 ms | 4.95 ms | median | 288 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-latency | 0.925 | 0.925 | 0.925 | median | 288 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 288 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 288 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 288 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 3.2 | 3.14 | 3.21 | median | 571 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 205 | 205 | 205 | median | 571 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 2.86 MB | 2.86 MB | 2.87 MB | median | 571 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 6.69 kB | 6.24 kB | 6.83 kB | median | 571 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 571 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 571 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 149 kB | 149 kB | 150 kB | median | 571 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.64 | 0.64 | 0.643 | median | 571 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 7.93 ms | 7.93 ms | 7.95 ms | median | 571 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 2.78 | 2.76 | 2.79 | median | 571 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.357 | 0.35 | 0.359 | median | 571 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 2.87 MB | 2.86 MB | 2.87 MB | median | 571 |
| <a id="empty-views-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 0 | 0 | 1 | median | 571 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 464 ms | 460 ms | 465 ms | median | 571 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 1.14 s | 1.1 s | 1.24 s | median | 571 |
| <a id="longest-gap-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 921 ms | 918 ms | 1.14 s | median | 571 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 9.49 | 9.48 | 9.49 | median | 1707 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12 | 12 | 12 | median | 1707 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 1707 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 1707 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 4.49 kB | 4.49 kB | 4.49 kB | median | 1707 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 1707 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.432 | 0.432 | 0.432 | median | 1707 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 5.35 ms | 5.35 ms | 5.35 ms | median | 1707 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 0.926 | 0.926 | 0.926 | median | 1707 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 1.06 | 1.06 | 1.06 | median | 1707 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 1707 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 155 ms | 155 ms | 155 ms | median | 1707 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 197 ms | 189 ms | 197 ms | median | 1707 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.938 | 0.933 | 0.947 | median | 168 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 215 | 213 | 215 | median | 168 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 3 MB | 2.97 MB | 3.01 MB | median | 168 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 3.75 kB | 3.7 kB | 3.99 kB | median | 168 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.14 kB | 1.13 kB | 1.15 kB | median | 168 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 2.83 MB | 2.8 MB | 2.84 MB | median | 168 |
| <a id="chain-bytes-block-resolver-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-resolver | 39.3 B | 19.6 B | 39.7 B | median | 168 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 162 kB | 160 kB | 162 kB | median | 168 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.675 | 0.67 | 0.675 | median | 168 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 8.35 ms | 8.3 ms | 8.37 ms | median | 168 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 9.78 | 9.71 | 10.1 | median | 168 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.116 | 0.116 | 0.117 | median | 168 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 3 MB | 2.97 MB | 3.01 MB | median | 168 |
| <a id="empty-views-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 2 | 1.5 | 2 | median | 168 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 1.65 s | 1.64 s | 1.7 s | median | 168 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 2.49 s | 2.48 s | 2.57 s | median | 168 |
| <a id="longest-gap-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 2.72 s | 2.64 s | 2.72 s | median | 168 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 5.69 | 5.66 | 5.69 | median | 1021 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 12 | 12 | 12 | median | 1021 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 1021 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 34.3 B | 30.8 B | 54.5 B | median | 1021 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 1021 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 4.83 kB | 4.83 kB | 4.86 kB | median | 1021 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 1021 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.435 | 0.434 | 0.435 | median | 1021 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 5.38 ms | 5.38 ms | 5.39 ms | median | 1021 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 1.47 | 1.46 | 1.47 | median | 1021 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.703 | 0.697 | 0.708 | median | 1021 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 1021 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality | 247 ms | 246 ms | 247 ms | median | 1021 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 294 ms | 294 ms | 295 ms | median | 1021 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 8.06 | 8.06 | 8.06 | median | 485 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 205 | 205 | 205 | median | 485 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 2.86 MB | 2.86 MB | 2.87 MB | median | 485 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 485 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 485 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 485 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 0.634 | 0.633 | 0.634 | median | 485 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 7.84 ms | 7.84 ms | 7.85 ms | median | 485 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 1.11 | 1.11 | 1.11 | median | 485 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 0.898 | 0.898 | 0.898 | median | 485 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 2.87 MB | 2.87 MB | 2.87 MB | median | 485 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 186 ms | 186 ms | 186 ms | median | 485 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 485 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>block-rate | 9.64 | 9.64 | 9.65 | median | 577 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes | 11.9 | 11.9 | 11.9 | median | 577 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 577 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 577 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 4.45 kB | 4.45 kB | 4.46 kB | median | 577 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 577 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu | 0.431 | 0.43 | 0.431 | median | 577 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-cpu-block | 5.33 ms | 5.33 ms | 5.33 ms | median | 577 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-latency | 0.925 | 0.925 | 0.925 | median | 577 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 577 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 577 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality | 154 ms | 154 ms | 154 ms | median | 577 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 577 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 2.96 | 2.96 | 2.96 | median | 177 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 206 | 206 | 206 | median | 177 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 2.85 MB | 2.85 MB | 2.87 MB | median | 177 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.1 kB | median | 177 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 2.69 MB | 2.69 MB | 2.7 MB | median | 177 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 177 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.631 | 0.629 | 0.633 | median | 177 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 7.94 ms | 7.92 ms | 7.96 ms | median | 177 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 3.01 | 3.01 | 3.01 | median | 177 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.332 | 0.332 | 0.332 | median | 177 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 2.86 MB | 2.86 MB | 2.87 MB | median | 177 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 506 ms | 506 ms | 506 ms | median | 177 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 508 ms | 508 ms | 508 ms | median | 177 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 8.38 | 8.38 | 8.38 | median | 504 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 12 | 12 | 12 | median | 504 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 504 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 504 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.4 kB | 4.4 kB | 4.4 kB | median | 504 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 504 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.41 | 0.409 | 0.41 | median | 504 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 5.16 ms | 5.15 ms | 5.16 ms | median | 504 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.04 | 1.04 | 1.04 | median | 504 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.939 | 0.939 | 0.939 | median | 504 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 504 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 175 ms | 175 ms | 175 ms | median | 504 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 176 ms | 176 ms | 176 ms | median | 504 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 8.06 | 8.06 | 8.06 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 207 | 207 | 207 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 2.86 MB | 2.86 MB | 2.86 MB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.7 MB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.62 | 0.62 | 0.621 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 7.66 ms | 7.66 ms | 7.67 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.11 | 1.11 | 1.11 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.898 | 0.898 | 0.898 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 2.87 MB | 2.87 MB | 2.87 MB | median | 243 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 186 ms | 186 ms | 186 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 243 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 9.65 | 9.64 | 9.65 | median | 289 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 12.1 | 12.1 | 12.1 | median | 289 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 289 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 289 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 289 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 289 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.411 | 0.409 | 0.411 | median | 289 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 5.07 ms | 5.05 ms | 5.07 ms | median | 289 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.925 | 0.925 | 0.925 | median | 289 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.08 | 1.07 | 1.08 | median | 289 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 289 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 154 ms | 154 ms | 154 ms | median | 289 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 289 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 9.18 | 9.16 | 9.18 | median | 1100 |
| <a id="empty-views-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 1 | 1 | 1.5 | median | 1100 |
| <a id="join-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 566 | 556 | 566 | median | 1100 |
| <a id="join-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 40.8 MB | 39.3 MB | 43.5 MB | median | 1100 |
| <a id="join-bytes-backfill-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 31.2 MB | 30.4 MB | 31.3 MB | median | 1100 |
| <a id="join-time-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 6.17 s | 6 s | 6.39 s | median | 1100 |
| <a id="longest-gap-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 2.15 s | 2.15 s | 2.15 s | median | 1100 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = timed, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>block-rate | 8.03 | 8.02 | 8.03 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes | 207 | 207 | 207 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block | 2.86 MB | 2.85 MB | 2.86 MB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-certificates | 2.69 MB | 2.69 MB | 2.7 MB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu | 0.701 | 0.697 | 0.716 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu-block | 8.86 ms | 8.75 ms | 9.03 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-latency | 1.11 | 1.11 | 1.11 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-rate | 0.902 | 0.901 | 0.903 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-wire-block | 2.86 MB | 2.86 MB | 2.86 MB | median | 240 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>finality | 187 ms | 187 ms | 187 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>finality-p99 | 190 ms | 190 ms | 190 ms | median | 240 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = timed, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>block-rate | 9.54 | 9.54 | 9.54 | median | 285 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes | 12 | 12 | 12.1 | median | 285 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block | 166 kB | 166 kB | 167 kB | median | 285 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.1 kB | median | 285 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-certificates | 4.35 kB | 4.35 kB | 4.36 kB | median | 285 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 285 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu | 0.416 | 0.412 | 0.422 | median | 285 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu-block | 5.26 ms | 5.18 ms | 5.33 ms | median | 285 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-latency | 0.928 | 0.928 | 0.928 | median | 285 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 285 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-wire-block | 170 kB | 170 kB | 170 kB | median | 285 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>finality | 156 ms | 156 ms | 156 ms | median | 285 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 285 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.62 | 9.62 | 9.62 | median | 290 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 12.1 | 12.1 | 12.1 | median | 290 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 167 kB | 167 kB | 167 kB | median | 290 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.09 kB | 1.09 kB | 1.09 kB | median | 290 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 4.39 kB | 4.37 kB | 4.39 kB | median | 290 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 162 kB | 161 kB | 162 kB | median | 290 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.412 | 0.411 | 0.419 | median | 290 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 5.08 ms | 5.06 ms | 5.18 ms | median | 290 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.926 | 0.926 | 0.927 | median | 290 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.07 | 1.07 | 1.07 | median | 290 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 171 kB | 171 kB | 171 kB | median | 290 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 155 ms | 155 ms | 155 ms | median | 290 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 290 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = real, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>block-rate | 7.42 | 7.42 | 7.42 | median | 224 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes | 27.1 | 27.1 | 27.2 | median | 224 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block | 2.97 MB | 2.96 MB | 2.97 MB | median | 224 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-blocks | 95.9 kB | 95.9 kB | 95.9 kB | median | 224 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 224 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 224 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu | 0.707 | 0.707 | 0.711 | median | 224 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu-block | 9.07 ms | 9 ms | 9.15 ms | median | 224 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 224 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-rate | 0.944 | 0.944 | 0.944 | median | 224 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>chain-wire-block | 2.98 MB | 2.97 MB | 2.98 MB | median | 224 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>finality | 196 ms | 196 ms | 196 ms | median | 224 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>finality-p99 | 199 ms | 199 ms | 199 ms | median | 224 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>link-lateness | 3.56 µs | 3.52 µs | 5.16 µs | median | 224 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-real-library-plain-group-single"></a>pinned | 1 | 1 | 1 | median | 224 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = real, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>block-rate | 8.03 | 8.02 | 8.03 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes | 2.39 | 2.39 | 2.39 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block | 261 kB | 261 kB | 261 kB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-blocks | 95.8 kB | 95.8 kB | 95.9 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-certificates | 4.35 kB | 4.35 kB | 4.36 kB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu | 0.432 | 0.43 | 0.44 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-cpu-block | 5.54 ms | 5.48 ms | 5.66 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-latency | 0.961 | 0.961 | 0.961 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>chain-wire-block | 265 kB | 265 kB | 265 kB | median | 240 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>finality | 175 ms | 175 ms | 176 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>finality-p99 | 179 ms | 179 ms | 179 ms | median | 240 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>link-lateness | 4.62 µs | 4.52 µs | 4.83 µs | median | 240 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-real-library-plain-group-single"></a>pinned | 1 | 1 | 1 | median | 240 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 27.3 | 27.3 | 27.3 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 95.5 kB | 95.5 kB | 95.5 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.7 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.832 | 0.809 | 0.843 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 12.2 ms | 12.2 ms | 12.5 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 1.07 | 1.07 | 1.07 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 0.952 | 0.952 | 0.953 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality | 196 ms | 196 ms | 196 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 198 ms | 198 ms | 199 ms | median | 225 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 6.29 µs | 6.23 µs | 7.54 µs | median | 225 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, slow-ms = 5, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>block-rate | 7.19 | 7.17 | 7.21 | median | 215 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-bytes | 2.39 | 2.39 | 2.41 | median | 215 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-bytes-block | 261 kB | 261 kB | 262 kB | median | 215 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-bytes-block-blocks | 96.2 kB | 96 kB | 96.5 kB | median | 215 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-bytes-block-certificates | 4.37 kB | 4.36 kB | 4.37 kB | median | 215 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 215 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-cpu | 1.23 | 1.13 | 1.28 | median | 215 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-cpu-block | 17.1 ms | 17 ms | 17.8 ms | median | 215 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-latency | 1.04 | 1.03 | 1.04 | median | 215 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-rate | 0.916 | 0.914 | 0.923 | median | 215 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>chain-wire-block | 265 kB | 265 kB | 266 kB | median | 215 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>finality | 190 ms | 190 ms | 191 ms | median | 215 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>finality-p99 | 194 ms | 193 ms | 195 ms | median | 215 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>link-lateness | 10.6 µs | 8.47 µs | 11.5 µs | median | 215 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-slow-ms5-group-real"></a>pinned | 1 | 1 | 1 | median | 215 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 8.01 | 7.99 | 8.02 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 2.42 | 2.41 | 2.42 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 263 kB | 262 kB | 263 kB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 96.5 kB | 96.1 kB | 96.8 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 4.36 kB | 4.36 kB | 4.37 kB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.526 | 0.516 | 0.535 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 7.84 ms | 7.6 ms | 8.13 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.958 | 0.958 | 0.959 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 267 kB | 266 kB | 267 kB | median | 240 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 176 ms | 176 ms | 176 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 178 ms | 178 ms | 179 ms | median | 240 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 13.1 µs | 12.2 µs | 13.2 µs | median | 240 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 240 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = real, library = plain, warm-ms = 8000, span-ms = 20000, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>empty-views | 19 | 19 | 19 | median | 0 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 20 s | 20 s | 20 s | median | 0 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = real, library = plain, warm-ms = 8000, span-ms = 20000, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>block-rate | 6.9 | 6.9 | 6.95 | median | 416 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes | 2.19 | 2.18 | 2.21 | median | 416 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block | 230 kB | 229 kB | 230 kB | median | 416 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-blocks | 94.3 kB | 93.9 kB | 94.6 kB | median | 416 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-certificates | 3.28 kB | 3.27 kB | 3.28 kB | median | 416 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-votes | 133 kB | 132 kB | 133 kB | median | 416 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-cpu | 0.489 | 0.464 | 0.495 | median | 416 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-cpu-block | 8.38 ms | 7.79 ms | 8.48 ms | median | 416 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-latency | 0.95 | 0.949 | 0.95 | median | 416 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-rate | 1.04 | 1.03 | 1.04 | median | 416 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-wire-block | 233 kB | 232 kB | 234 kB | median | 416 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>empty-views | 64 | 64 | 64 | median | 416 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>finality | 172 ms | 172 ms | 172 ms | median | 416 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>finality-p99 | 176 ms | 175 ms | 176 ms | median | 416 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>link-lateness | 2.98 µs | 2.87 µs | 3.06 µs | median | 416 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 557 ms | 556 ms | 558 ms | median | 416 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>pinned | 1 | 1 | 1 | median | 416 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = real, library = plain, warm-ms = 8000, span-ms = 20000, group = real

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>block-rate | 6.9 | 6.9 | 6.92 | median | 415 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes | 2.2 | 2.2 | 2.21 | median | 415 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block | 230 kB | 230 kB | 230 kB | median | 415 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-blocks | 94.3 kB | 93.9 kB | 94.3 kB | median | 415 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-certificates | 3.28 kB | 3.28 kB | 3.28 kB | median | 415 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-bytes-block-votes | 133 kB | 133 kB | 133 kB | median | 415 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-cpu | 0.458 | 0.454 | 0.464 | median | 415 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-cpu-block | 8.09 ms | 7.73 ms | 8.21 ms | median | 415 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-latency | 0.946 | 0.945 | 0.953 | median | 415 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-rate | 1.07 | 1.05 | 1.07 | median | 415 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>chain-wire-block | 233 kB | 233 kB | 234 kB | median | 415 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>empty-views | 65 | 65 | 65 | median | 415 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>finality | 172 ms | 171 ms | 172 ms | median | 415 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>finality-p99 | 175 ms | 175 ms | 176 ms | median | 415 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>link-lateness | 3.1 µs | 3.03 µs | 3.2 µs | median | 415 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>longest-gap | 178 ms | 178 ms | 178 ms | median | 415 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-real-library-plain-warm-ms8000-span-ms20000-group-real"></a>pinned | 1 | 1 | 1 | median | 415 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>block-rate | 7.44 | 7.44 | 7.44 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes | 27.2 | 27.2 | 27.2 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-blocks | 95.6 kB | 95.6 kB | 95.6 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-votes | 162 kB | 161 kB | 162 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu | 0.637 | 0.636 | 0.638 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu-block | 8.1 ms | 8.09 ms | 8.11 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-latency | 1.07 | 1.07 | 1.07 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-rate | 0.945 | 0.944 | 0.945 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>finality | 196 ms | 196 ms | 196 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-single"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = table, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>block-rate | 8.06 | 8.05 | 8.06 | median | 242 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes | 2.39 | 2.39 | 2.4 | median | 242 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block | 261 kB | 261 kB | 262 kB | median | 242 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-blocks | 95.5 kB | 95.5 kB | 96.1 kB | median | 242 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-certificates | 4.37 kB | 4.36 kB | 4.37 kB | median | 242 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 242 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu | 0.417 | 0.416 | 0.418 | median | 242 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-cpu-block | 5.3 ms | 5.29 ms | 5.32 ms | median | 242 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-latency | 0.958 | 0.958 | 0.958 | median | 242 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 242 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>chain-wire-block | 265 kB | 265 kB | 266 kB | median | 242 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>finality | 175 ms | 175 ms | 175 ms | median | 242 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-single"></a>finality-p99 | 177 ms | 177 ms | 177 ms | median | 242 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 7.44 | 7.44 | 7.44 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 27.2 | 27.2 | 27.2 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 95.6 kB | 95.6 kB | 95.6 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 162 kB | 161 kB | 162 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.637 | 0.636 | 0.638 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 8.1 ms | 8.09 ms | 8.11 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.07 | 1.07 | 1.07 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.945 | 0.944 | 0.945 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 196 ms | 196 ms | 196 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 8.06 | 8.05 | 8.06 | median | 242 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 2.39 | 2.39 | 2.4 | median | 242 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 261 kB | 261 kB | 262 kB | median | 242 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 95.5 kB | 95.5 kB | 96.1 kB | median | 242 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.36 kB | 4.37 kB | median | 242 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 242 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.417 | 0.416 | 0.418 | median | 242 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 5.3 ms | 5.29 ms | 5.32 ms | median | 242 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.958 | 0.958 | 0.958 | median | 242 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 242 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 265 kB | 265 kB | 266 kB | median | 242 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 175 ms | 175 ms | 175 ms | median | 242 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 177 ms | 177 ms | 177 ms | median | 242 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 2.45 | 2.45 | 2.45 | median | 441 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 26.6 | 26.6 | 26.6 | median | 441 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 2.97 MB | 2.97 MB | 2.98 MB | median | 441 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 11.4 kB | 10.9 kB | 11.4 kB | median | 441 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 96.2 kB | 96.2 kB | 96.7 kB | median | 441 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 2.71 MB | 2.7 MB | 2.71 MB | median | 441 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 158 kB | 157 kB | 158 kB | median | 441 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.662 | 0.662 | 0.663 | median | 441 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 8.4 ms | 8.39 ms | 8.41 ms | median | 441 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 2.12 | 2.12 | 2.12 | median | 441 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.454 | 0.454 | 0.456 | median | 441 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.98 MB | median | 441 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 0 | 0 | 0.5 | median | 441 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 557 ms | 556 ms | 557 ms | median | 441 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 952 ms | 931 ms | 955 ms | median | 441 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 823 ms | 818 ms | 1.12 s | median | 441 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 4.78 | 4.68 | 4.8 | median | 850 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes | 2.35 | 2.34 | 2.36 | median | 850 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block | 262 kB | 262 kB | 263 kB | median | 850 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-backfill | 3.22 kB | 2.86 kB | 3.32 kB | median | 850 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-blocks | 96 kB | 96 kB | 96.2 kB | median | 850 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-certificates | 4.85 kB | 4.8 kB | 4.91 kB | median | 850 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-bytes-block-votes | 158 kB | 158 kB | 159 kB | median | 850 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu | 0.449 | 0.449 | 0.45 | median | 850 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-cpu-block | 5.69 ms | 5.69 ms | 5.7 ms | median | 850 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-latency | 0.978 | 0.977 | 0.979 | median | 850 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-rate | 0.887 | 0.868 | 0.892 | median | 850 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>chain-wire-block | 266 kB | 266 kB | 267 kB | median | 850 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality | 257 ms | 256 ms | 257 ms | median | 850 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>finality-p99 | 435 ms | 430 ms | 435 ms | median | 850 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.0167 | 0.00833 | 0.025 | median | 3 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 34 | 33.5 | 34.5 | median | 3 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 58.8 s | 42.4 s | 59.4 s | median | 3 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>block-rate | 0.0167 | 0.00833 | 0.0313 | median | 4 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>empty-views | 33 | 32.5 | 33 | median | 4 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>longest-gap | 38.2 s | 37.6 s | 49.1 s | median | 4 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 448 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes | 27.2 | 27.2 | 27.3 | median | 448 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 448 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 448 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 448 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 448 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu | 0.656 | 0.656 | 0.657 | median | 448 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 8.31 ms | 8.3 ms | 8.31 ms | median | 448 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 448 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-rate | 0.944 | 0.944 | 0.944 | median | 448 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 2.96 MB | 2.96 MB | 2.97 MB | median | 448 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 196 ms | 196 ms | 196 ms | median | 448 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 197 ms | 196 ms | 197 ms | median | 448 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>block-rate | 8.1 | 8.1 | 8.1 | median | 486 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes | 2.4 | 2.4 | 2.41 | median | 486 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 486 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 486 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-certificates | 4.46 kB | 4.46 kB | 4.46 kB | median | 486 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 486 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu | 0.45 | 0.45 | 0.45 | median | 486 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-cpu-block | 5.69 ms | 5.69 ms | 5.69 ms | median | 486 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-latency | 0.957 | 0.956 | 0.957 | median | 486 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 486 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 486 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality | 174 ms | 174 ms | 174 ms | median | 486 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 486 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 671 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 27.2 | 27.2 | 27.2 | median | 671 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 2.97 MB | 2.96 MB | 2.97 MB | median | 671 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 671 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 2.71 MB | 2.7 MB | 2.71 MB | median | 671 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 671 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 0.658 | 0.657 | 0.658 | median | 671 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 8.31 ms | 8.31 ms | 8.31 ms | median | 671 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 671 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 0.973 | 0.973 | 0.977 | median | 671 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 671 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 196 ms | 196 ms | 196 ms | median | 671 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 671 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>block-rate | 8.1 | 8.1 | 8.1 | median | 729 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes | 2.41 | 2.4 | 2.41 | median | 729 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 729 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 96.2 kB | 96.1 kB | 96.2 kB | median | 729 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 4.43 kB | 4.43 kB | 4.43 kB | median | 729 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 729 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu | 0.45 | 0.45 | 0.451 | median | 729 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-cpu-block | 5.7 ms | 5.69 ms | 5.7 ms | median | 729 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-latency | 0.957 | 0.956 | 0.957 | median | 729 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-rate | 1.06 | 1.06 | 1.06 | median | 729 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 729 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality | 174 ms | 174 ms | 174 ms | median | 729 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 729 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>block-rate | 7.89 | 7.88 | 7.9 | median | 237 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes | 2.41 | 2.41 | 2.41 | median | 237 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 237 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-blocks | 96.3 kB | 96.2 kB | 96.3 kB | median | 237 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-certificates | 4.38 kB | 4.37 kB | 4.38 kB | median | 237 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 237 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu | 0.878 | 0.875 | 0.879 | median | 237 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-cpu-block | 11.1 ms | 11.1 ms | 11.1 ms | median | 237 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-latency | 0.974 | 0.974 | 0.975 | median | 237 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-rate | 0.999 | 0.998 | 1 | median | 237 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 237 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality | 177 ms | 177 ms | 177 ms | median | 237 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>finality-p99 | 179 ms | 179 ms | 179 ms | median | 237 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 2.32 | 2.32 | 2.32 | median | 141 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 27.2 | 27.2 | 27.2 | median | 141 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 141 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 95.3 kB | 95.3 kB | 95.3 kB | median | 141 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 141 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 160 kB | 160 kB | 160 kB | median | 141 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.646 | 0.646 | 0.647 | median | 141 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 8.29 ms | 8.29 ms | 8.3 ms | median | 141 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.65 | 1.65 | 1.65 | median | 141 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.715 | 0.715 | 0.715 | median | 141 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 141 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 600 ms | 600 ms | 600 ms | median | 141 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 658 ms | 630 ms | 658 ms | median | 141 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>block-rate | 3.14 | 3.14 | 3.14 | median | 189 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes | 2.41 | 2.41 | 2.41 | median | 189 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block | 262 kB | 262 kB | 263 kB | median | 189 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-blocks | 96.4 kB | 96.4 kB | 96.4 kB | median | 189 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-certificates | 4.38 kB | 4.38 kB | 4.38 kB | median | 189 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 189 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu | 0.43 | 0.43 | 0.431 | median | 189 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-cpu-block | 5.52 ms | 5.51 ms | 5.52 ms | median | 189 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-latency | 1.03 | 1.03 | 1.03 | median | 189 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-rate | 0.969 | 0.969 | 0.969 | median | 189 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 189 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality | 373 ms | 373 ms | 374 ms | median | 189 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>finality-p99 | 375 ms | 375 ms | 375 ms | median | 189 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 7.45 | 7.45 | 7.45 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 27.2 | 27.2 | 27.3 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.97 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 95.4 kB | 95.4 kB | 95.4 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.642 | 0.64 | 0.642 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 8.12 ms | 8.11 ms | 8.12 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.944 | 0.944 | 0.944 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 2.96 MB | 2.96 MB | 2.97 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 196 ms | 196 ms | 196 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 196 ms | 196 ms | 197 ms | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 2, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>block-rate | 7.85 | 7.85 | 7.85 | median | 234 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes | 2.42 | 2.42 | 2.42 | median | 234 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block | 263 kB | 263 kB | 263 kB | median | 234 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-blocks | 96.7 kB | 96.7 kB | 96.7 kB | median | 234 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 234 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 234 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-cpu | 0.745 | 0.745 | 0.746 | median | 234 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-cpu-block | 9.43 ms | 9.42 ms | 9.44 ms | median | 234 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-latency | 0.978 | 0.978 | 0.978 | median | 234 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-rate | 0.994 | 0.994 | 0.994 | median | 234 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>chain-wire-block | 267 kB | 267 kB | 267 kB | median | 234 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>finality | 178 ms | 178 ms | 178 ms | median | 234 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>finality-p99 | 179 ms | 179 ms | 179 ms | median | 234 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 5, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>block-rate | 7.49 | 7.49 | 7.5 | median | 224 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes | 2.41 | 2.41 | 2.41 | median | 224 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 224 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-blocks | 96.2 kB | 96.2 kB | 96.3 kB | median | 224 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.36 kB | 4.37 kB | median | 224 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-bytes-block-votes | 162 kB | 161 kB | 162 kB | median | 224 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-cpu | 1.22 | 1.22 | 1.22 | median | 224 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-cpu-block | 15.5 ms | 15.4 ms | 15.5 ms | median | 224 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-latency | 1.01 | 1.01 | 1.01 | median | 224 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-rate | 0.949 | 0.948 | 0.949 | median | 224 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 224 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>finality | 184 ms | 184 ms | 184 ms | median | 224 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>finality-p99 | 185 ms | 185 ms | 185 ms | median | 224 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 8.1 | 8.1 | 8.1 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 2.4 | 2.4 | 2.41 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.426 | 0.426 | 0.427 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 5.4 ms | 5.39 ms | 5.4 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.956 | 0.956 | 0.957 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 174 ms | 174 ms | 174 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 243 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 0 | 0 | 0 | median | 0 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 57 | 57 | 57 | median | 0 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 60 s | 60 s | 60 s | median | 0 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>block-rate | 8.05 | 7.86 | 8.05 | median | 951 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>empty-views | 0 | 0 | 0.5 | median | 951 |
| <a id="join-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-blocks | 480 | 472 | 480 | median | 951 |
| <a id="join-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes | 90.7 MB | 87.2 MB | 92 MB | median | 951 |
| <a id="join-bytes-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-bytes-backfill | 77.6 MB | 75.6 MB | 77.6 MB | median | 951 |
| <a id="join-time-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>join-time | 5.53 s | 5.3 s | 5.59 s | median | 951 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>longest-gap | 397 ms | 397 ms | 1.28 s | median | 951 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.59 | 1.59 | 1.59 | median | 306 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 23.5 | 23.4 | 23.5 | median | 306 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 3.68 MB | 3.68 MB | 3.68 MB | median | 306 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 306 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 3.34 MB | 3.34 MB | 3.34 MB | median | 306 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 199 kB | 199 kB | 199 kB | median | 306 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.655 | 0.65 | 0.663 | median | 306 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 9.96 ms | 9.96 ms | 9.96 ms | median | 306 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 306 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.878 | 0.83 | 0.906 | median | 306 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 3.68 MB | 3.68 MB | 3.68 MB | median | 306 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 306 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 196 ms | 196 ms | 196 ms | median | 306 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 197 ms | 196 ms | 197 ms | median | 306 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 8.55 s | 8.55 s | 8.55 s | median | 306 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>block-rate | 1.62 | 1.62 | 1.62 | median | 306 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes | 2.2 | 2.2 | 2.21 | median | 306 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block | 345 kB | 345 kB | 345 kB | median | 306 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 306 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-certificates | 4.88 kB | 4.88 kB | 4.88 kB | median | 306 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-bytes-block-votes | 199 kB | 199 kB | 199 kB | median | 306 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu | 0.435 | 0.431 | 0.439 | median | 306 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-cpu-block | 6.6 ms | 6.59 ms | 6.61 ms | median | 306 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-latency | 0.957 | 0.956 | 0.957 | median | 306 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-rate | 0.893 | 0.844 | 0.922 | median | 306 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>chain-wire-block | 350 kB | 350 kB | 350 kB | median | 306 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>empty-views | 48 | 48 | 48 | median | 306 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality | 174 ms | 174 ms | 174 ms | median | 306 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 306 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>longest-gap | 8.53 s | 8.53 s | 8.53 s | median | 306 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 7.27 | 7.27 | 7.27 | median | 654 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 21.8 | 21.6 | 21.8 | median | 654 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 654 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 39.9 kB | 39.9 kB | 39.9 kB | median | 654 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 94.7 kB | 94.7 kB | 94.7 kB | median | 654 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.7 MB | median | 654 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 136 kB | 136 kB | 136 kB | median | 654 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.639 | 0.634 | 0.639 | median | 654 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 7.03 ms | 7.03 ms | 7.04 ms | median | 654 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 654 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 1.1 | 1.08 | 1.1 | median | 654 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 2.98 MB | 2.98 MB | 2.98 MB | median | 654 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 654 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 197 ms | 197 ms | 197 ms | median | 654 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 334 ms | 334 ms | 335 ms | median | 654 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 189 ms | 189 ms | 189 ms | median | 654 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 6.23 | 6.22 | 6.25 | median | 561 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 2.09 | 2.08 | 2.1 | median | 561 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 287 kB | 286 kB | 287 kB | median | 561 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-backfill | 36.8 kB | 36.7 kB | 37 kB | median | 561 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 98.8 kB | 98.7 kB | 98.9 kB | median | 561 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 12.5 kB | 12.5 kB | 12.6 kB | median | 561 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 138 kB | 138 kB | 139 kB | median | 561 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.447 | 0.444 | 0.448 | median | 561 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 4.93 ms | 4.92 ms | 4.94 ms | median | 561 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.959 | 0.959 | 0.959 | median | 561 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.944 | 0.926 | 0.945 | median | 561 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 290 kB | 290 kB | 291 kB | median | 561 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 0 | 0 | 0 | median | 561 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 176 ms | 175 ms | 176 ms | median | 561 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 513 ms | 513 ms | 513 ms | median | 561 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 297 ms | 297 ms | 297 ms | median | 561 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 7.1 | 7.1 | 7.1 | median | 426 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 2.19 | 2.18 | 2.19 | median | 426 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 228 kB | 228 kB | 228 kB | median | 426 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 93.6 kB | 93.6 kB | 93.6 kB | median | 426 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 3.26 kB | 3.26 kB | 3.26 kB | median | 426 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 131 kB | 131 kB | 131 kB | median | 426 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.377 | 0.376 | 0.378 | median | 426 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 5.56 ms | 5.56 ms | 5.56 ms | median | 426 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.957 | 0.957 | 0.957 | median | 426 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 426 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 231 kB | 231 kB | 231 kB | median | 426 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 64 | 64 | 64 | median | 426 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 169 ms | 169 ms | 169 ms | median | 426 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 171 ms | 171 ms | 171 ms | median | 426 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 539 ms | 539 ms | 539 ms | median | 426 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>block-rate | 7.05 | 7.05 | 7.05 | median | 423 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes | 2.18 | 2.18 | 2.19 | median | 423 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block | 229 kB | 229 kB | 229 kB | median | 423 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-blocks | 94.3 kB | 94.3 kB | 94.3 kB | median | 423 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-certificates | 3.28 kB | 3.28 kB | 3.28 kB | median | 423 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-bytes-block-votes | 132 kB | 132 kB | 132 kB | median | 423 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu | 0.372 | 0.368 | 0.373 | median | 423 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-cpu-block | 5.58 ms | 5.57 ms | 5.58 ms | median | 423 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-latency | 0.957 | 0.957 | 0.957 | median | 423 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-rate | 1.05 | 1.05 | 1.06 | median | 423 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>chain-wire-block | 232 kB | 232 kB | 232 kB | median | 423 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>empty-views | 67 | 67 | 67 | median | 423 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality | 169 ms | 169 ms | 169 ms | median | 423 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>finality-p99 | 171 ms | 171 ms | 171 ms | median | 423 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>longest-gap | 172 ms | 172 ms | 173 ms | median | 423 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.27 | 5.27 | 5.37 | median | 480 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 23.5 | 23.5 | 23.5 | median | 480 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 3.66 MB | 3.66 MB | 3.66 MB | median | 480 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 141 kB | 141 kB | 141 kB | median | 480 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 3.32 MB | 3.32 MB | 3.32 MB | median | 480 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 198 kB | 198 kB | 198 kB | median | 480 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.584 | 0.582 | 0.584 | median | 480 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 8.66 ms | 8.66 ms | 8.67 ms | median | 480 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 480 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.924 | 0.921 | 0.944 | median | 480 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 3.66 MB | 3.66 MB | 3.66 MB | median | 480 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 72 | 72 | 73.5 | median | 480 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 198 ms | 198 ms | 198 ms | median | 480 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 199 ms | 199 ms | 199 ms | median | 480 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 4.6 s | 3.94 s | 4.6 s | median | 480 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>block-rate | 5.53 | 5.53 | 5.55 | median | 499 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes | 2.24 | 2.23 | 2.24 | median | 499 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block | 347 kB | 347 kB | 347 kB | median | 499 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-blocks | 142 kB | 142 kB | 142 kB | median | 499 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-certificates | 4.95 kB | 4.94 kB | 4.95 kB | median | 499 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-bytes-block-votes | 200 kB | 200 kB | 200 kB | median | 499 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu | 0.403 | 0.401 | 0.403 | median | 499 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-cpu-block | 5.98 ms | 5.98 ms | 5.98 ms | median | 499 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-latency | 0.962 | 0.962 | 0.962 | median | 499 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-rate | 0.971 | 0.971 | 0.974 | median | 499 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>chain-wire-block | 352 kB | 351 kB | 352 kB | median | 499 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>empty-views | 80 | 80 | 80 | median | 499 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality | 177 ms | 177 ms | 177 ms | median | 499 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 499 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>longest-gap | 5.54 s | 5.54 s | 5.54 s | median | 499 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = off, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 7.45 | 7.45 | 7.46 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 27.2 | 27.2 | 27.3 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.97 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 95.4 kB | 95.4 kB | 96.1 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 2.7 MB | 2.7 MB | 2.71 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 162 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.643 | 0.642 | 0.645 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 8.12 ms | 8.12 ms | 8.15 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 1.08 | 1.08 | 1.08 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 0.943 | 0.943 | 0.943 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 2.96 MB | 2.96 MB | 2.97 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality | 196 ms | 196 ms | 196 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 197 ms | 197 ms | 197 ms | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = on, fault = calm, clock = table, library = plain, group = table

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>block-rate | 8.1 | 8.1 | 8.1 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes | 2.41 | 2.41 | 2.41 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-certificates | 4.37 kB | 4.37 kB | 4.37 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu | 0.426 | 0.426 | 0.426 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-cpu-block | 5.38 ms | 5.38 ms | 5.39 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-latency | 0.958 | 0.958 | 0.958 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality | 174 ms | 174 ms | 174 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 243 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = timed, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>block-rate | 7.43 | 7.43 | 7.43 | median | 225 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes | 27.4 | 27.2 | 27.4 | median | 225 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 225 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-blocks | 95.7 kB | 95.7 kB | 95.7 kB | median | 225 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-certificates | 2.71 MB | 2.71 MB | 2.71 MB | median | 225 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 225 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu | 0.735 | 0.731 | 0.743 | median | 225 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu-block | 9.56 ms | 9.46 ms | 9.7 ms | median | 225 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-latency | 1.07 | 1.07 | 1.07 | median | 225 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-rate | 0.947 | 0.947 | 0.947 | median | 225 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 225 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>finality | 197 ms | 197 ms | 197 ms | median | 225 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-timed-library-plain-group-single"></a>finality-p99 | 199 ms | 199 ms | 199 ms | median | 225 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = timed, library = plain, group = single

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>block-rate | 8.02 | 8.02 | 8.02 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes | 2.41 | 2.4 | 2.42 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block | 261 kB | 261 kB | 262 kB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-blocks | 95.9 kB | 95.9 kB | 96.5 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-certificates | 4.36 kB | 4.36 kB | 4.36 kB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-bytes-block-votes | 161 kB | 161 kB | 161 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu | 0.448 | 0.44 | 0.45 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-cpu-block | 5.83 ms | 5.7 ms | 5.88 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-latency | 0.96 | 0.96 | 0.961 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>chain-wire-block | 265 kB | 265 kB | 266 kB | median | 240 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>finality | 176 ms | 176 ms | 176 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-timed-library-plain-group-single"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 240 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 8.09 | 8.08 | 8.09 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 2.41 | 2.41 | 2.41 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 4.38 kB | 4.38 kB | 4.38 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.439 | 0.436 | 0.44 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 5.59 ms | 5.53 ms | 5.61 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.958 | 0.958 | 0.958 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 175 ms | 175 ms | 175 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 176 ms | 176 ms | 176 ms | median | 243 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 7.44 | 7.44 | 7.44 | median | 222 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 27.2 | 27.2 | 27.2 | median | 222 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 2.96 MB | 2.96 MB | 2.96 MB | median | 222 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 96.9 kB | 96.9 kB | 96.9 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 2.71 MB | 2.7 MB | 2.71 MB | median | 222 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 222 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.722 | 0.719 | 0.722 | median | 222 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 9.29 ms | 9.28 ms | 9.29 ms | median | 222 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 1.07 | 1.07 | 1.08 | median | 222 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 0.945 | 0.945 | 0.945 | median | 222 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 2.97 MB | 2.97 MB | 2.97 MB | median | 222 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 196 ms | 196 ms | 196 ms | median | 222 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 198 ms | 198 ms | 198 ms | median | 222 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 8.09 | 8.08 | 8.09 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 2.4 | 2.4 | 2.4 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.3 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 4.38 kB | 4.37 kB | 4.38 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.447 | 0.443 | 0.448 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 5.75 ms | 5.72 ms | 5.76 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.957 | 0.957 | 0.957 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 175 ms | 175 ms | 175 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 176 ms | 176 ms | 176 ms | median | 243 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.15 | 6.12 | 6.15 | median | 368 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.05 | 2.04 | 2.06 | median | 368 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 284 kB | 282 kB | 284 kB | median | 368 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 36.6 kB | 34.4 kB | 36.6 kB | median | 368 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.6 kB | 96.6 kB | 96.9 kB | median | 368 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 12.6 kB | 12.5 kB | 12.6 kB | median | 368 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 139 kB | 138 kB | 139 kB | median | 368 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.472 | 0.465 | 0.473 | median | 368 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 5.25 ms | 5.24 ms | 5.26 ms | median | 368 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.959 | 0.958 | 0.959 | median | 368 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 0.904 | 0.891 | 0.925 | median | 368 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 287 kB | 286 kB | 288 kB | median | 368 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 368 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 176 ms | 176 ms | 176 ms | median | 368 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 559 ms | 536 ms | 562 ms | median | 368 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 297 ms | 296 ms | 297 ms | median | 368 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 7.05 | 7.05 | 7.05 | median | 423 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.2 | 2.2 | 2.2 | median | 423 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 229 kB | 229 kB | 229 kB | median | 423 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 94.3 kB | 94.3 kB | 94.3 kB | median | 423 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 3.27 kB | 3.27 kB | 3.27 kB | median | 423 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 132 kB | 132 kB | 132 kB | median | 423 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.382 | 0.382 | 0.385 | median | 423 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 5.62 ms | 5.62 ms | 5.63 ms | median | 423 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.958 | 0.958 | 0.959 | median | 423 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.03 | 1.04 | median | 423 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 232 kB | 232 kB | 232 kB | median | 423 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 64 | 64 | 64 | median | 423 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 170 ms | 170 ms | 170 ms | median | 423 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 172 ms | 172 ms | 173 ms | median | 423 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 541 ms | 540 ms | 541 ms | median | 423 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 7 | 7 | 7.03 | median | 421 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.2 | 2.19 | 2.2 | median | 421 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 230 kB | 230 kB | 230 kB | median | 421 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 94.3 kB | 94.3 kB | 94.3 kB | median | 421 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 3.28 kB | 3.28 kB | 3.28 kB | median | 421 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 133 kB | 132 kB | 133 kB | median | 421 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.376 | 0.374 | 0.379 | median | 421 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 5.66 ms | 5.64 ms | 5.67 ms | median | 421 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.958 | 0.958 | 0.959 | median | 421 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.05 | 1.05 | 1.06 | median | 421 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 233 kB | 233 kB | 233 kB | median | 421 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 66 | 66 | 66.5 | median | 421 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 170 ms | 170 ms | 170 ms | median | 421 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 173 ms | 172 ms | 173 ms | median | 421 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 174 ms | 174 ms | 174 ms | median | 421 |

<a id="t17-n25-f16-library-mldsa-keys-cached"></a>

## t = 17, n = 25, f = 16, library = mldsa, keys = cached

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-library-mldsa-keys-cached"></a>verify-time | 479 µs | 479 µs | 480 µs | median | 496 |

<a id="t17-n25-f16-library-vector-messages-each-keys-cached"></a>

## t = 17, n = 25, f = 16, library = vector, messages = each, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t17-n25-f16-library-vector-messages-each-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-library-vector-messages-each-keys-cached"></a>verify-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-library-vector-messages-each-keys-cached"></a>verify-time | 86 µs | 85.5 µs | 86.5 µs | median | 1984 |

<a id="t17-n25-f16-library-vector-messages-one-keys-cached"></a>

## t = 17, n = 25, f = 16, library = vector, messages = one, keys = cached

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="store-key-t17-n25-f16-library-vector-messages-one-keys-cached"></a>store-key | 36.9 kB | 36.9 kB | 36.9 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-library-vector-messages-one-keys-cached"></a>verify-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-library-vector-messages-one-keys-cached"></a>verify-time | 86.2 µs | 85.7 µs | 86.6 µs | median | 1984 |

<a id="t17-n25-f16-library-aws-lc"></a>

## t = 17, n = 25, f = 16, library = aws-lc

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-library-aws-lc"></a>bytes-first | 3.31 kB | 3.31 kB | 3.31 kB | mean | 7 |
| <a id="bytes-keygen-t17-n25-f16-library-aws-lc"></a>bytes-keygen | 1.95 kB | 1.95 kB | 1.95 kB | mean | 7 |
| <a id="bytes-later-t17-n25-f16-library-aws-lc"></a>bytes-later | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="bytes-online-t17-n25-f16-library-aws-lc"></a>bytes-online | 3.31 kB | 3.31 kB | 3.31 kB | mean | 350 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-library-aws-lc"></a>coordinator-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="coordinator-bytes-later-t17-n25-f16-library-aws-lc"></a>coordinator-bytes-later | 544 B | 544 B | 544 B | mean | 350 |
| <a id="coordinator-bytes-online-t17-n25-f16-library-aws-lc"></a>coordinator-bytes-online | 544 B | 544 B | 544 B | mean | 350 |
| <a id="cpu-coordinator-t17-n25-f16-library-aws-lc"></a>cpu-coordinator | 915 µs | 914 µs | 916 µs | median | 350 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-library-aws-lc"></a>cpu-coordinator-keygen | 0 ms | 0 ms | 0 ms | median | 7 |
| <a id="cpu-coordinator-online-t17-n25-f16-library-aws-lc"></a>cpu-coordinator-online | 915 µs | 914 µs | 916 µs | median | 350 |
| <a id="cpu-party-t17-n25-f16-library-aws-lc"></a>cpu-party | 202 µs | 199 µs | 215 µs | median | 350 |
| <a id="cpu-party-keygen-t17-n25-f16-library-aws-lc"></a>cpu-party-keygen | 75.3 µs | 73.5 µs | 85.3 µs | median | 7 |
| <a id="cpu-party-mean-t17-n25-f16-library-aws-lc"></a>cpu-party-mean | 179 µs | 171 µs | 182 µs | median | 350 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-library-aws-lc"></a>cpu-party-mean-keygen | 57.1 µs | 56.7 µs | 57.4 µs | median | 7 |
| <a id="cpu-party-mean-online-t17-n25-f16-library-aws-lc"></a>cpu-party-mean-online | 179 µs | 171 µs | 182 µs | median | 350 |
| <a id="cpu-party-online-t17-n25-f16-library-aws-lc"></a>cpu-party-online | 202 µs | 199 µs | 215 µs | median | 350 |
| <a id="in-bytes-keygen-t17-n25-f16-library-aws-lc"></a>in-bytes-keygen | 0 B | 0 B | 0 B | mean | 7 |
| <a id="in-bytes-later-t17-n25-f16-library-aws-lc"></a>in-bytes-later | 32 B | 32 B | 32 B | mean | 350 |
| <a id="in-bytes-online-t17-n25-f16-library-aws-lc"></a>in-bytes-online | 32 B | 32 B | 32 B | mean | 350 |
| <a id="rounds-keygen-t17-n25-f16-library-aws-lc"></a>rounds-keygen | 1 | 1 | 1 | mean | 7 |
| <a id="rounds-online-t17-n25-f16-library-aws-lc"></a>rounds-online | 1 | 1 | 1 | mean | 350 |
| <a id="rounds-online-p90-t17-n25-f16-library-aws-lc"></a>rounds-online-p90 | 1 | 1 | 1 | p90 | 350 |
| <a id="store-t17-n25-f16-library-aws-lc"></a>store | 4.03 kB | 4.03 kB | 4.03 kB | mean | 7 |
| <a id="verify-bytes-t17-n25-f16-library-aws-lc"></a>verify-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-library-aws-lc"></a>verify-bytes-first | 105 kB | 105 kB | 105 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-library-aws-lc"></a>verify-time | 879 µs | 877 µs | 881 µs | median | 248 |
| <a id="wall-t17-n25-f16-library-aws-lc"></a>wall | 1.37 ms | 1.34 ms | 1.39 ms | median | 350 |
| <a id="wall-first-t17-n25-f16-library-aws-lc"></a>wall-first | 1.43 ms | 1.35 ms | 1.58 ms | median | 7 |
| <a id="wall-keygen-t17-n25-f16-library-aws-lc"></a>wall-keygen | 75.3 µs | 73.5 µs | 85.3 µs | median | 7 |
| <a id="wall-online-t17-n25-f16-library-aws-lc"></a>wall-online | 1.37 ms | 1.34 ms | 1.39 ms | median | 350 |
| <a id="wall-online-p90-t17-n25-f16-library-aws-lc"></a>wall-online-p90 | 1.56 ms | 1.34 ms | 1.86 ms | p90 | 350 |

<a id="t17-n25-f16-library-vector-messages-each"></a>

## t = 17, n = 25, f = 16, library = vector, messages = each

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-library-vector-messages-each"></a>verify-time | 315 µs | 315 µs | 316 µs | median | 496 |

<a id="t17-n25-f16-library-vector-messages-one"></a>

## t = 17, n = 25, f = 16, library = vector, messages = one

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-library-vector-messages-one"></a>verify-time | 316 µs | 315 µs | 318 µs | median | 496 |

<a id="t17-n25-f8-group-costs"></a>

## t = 17, n = 25, f = 8, group = costs

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-assemble-t17-n25-f8-group-costs"></a>cost-assemble | 8.97 µs | 8.97 µs | 8.97 µs | median | 1 |
| <a id="cost-check-t17-n25-f8-group-costs"></a>cost-check | 26.7 µs | 26.7 µs | 26.7 µs | median | 1 |
| <a id="cost-form-t17-n25-f8-group-costs"></a>cost-form | 9.31 µs | 9.31 µs | 9.31 µs | median | 1 |
| <a id="cost-form-vote-t17-n25-f8-group-costs"></a>cost-form-vote | 2.15 µs | 2.15 µs | 2.15 µs | median | 1 |
| <a id="cost-hash-t17-n25-f8-group-costs"></a>cost-hash | 2.1 ms | 2.1 ms | 2.1 ms | median | 1 |
| <a id="cost-later-check-t17-n25-f8-group-costs"></a>cost-later-check | 27.6 µs | 27.6 µs | 27.6 µs | median | 1 |
| <a id="cost-later-form-t17-n25-f8-group-costs"></a>cost-later-form | 8.69 µs | 8.69 µs | 8.69 µs | median | 1 |
| <a id="cost-later-form-vote-t17-n25-f8-group-costs"></a>cost-later-form-vote | 2.17 µs | 2.17 µs | 2.17 µs | median | 1 |
| <a id="cost-sign-t17-n25-f8-group-costs"></a>cost-sign | 3.02 µs | 3.02 µs | 3.02 µs | median | 1 |
| <a id="cost-single-t17-n25-f8-group-costs"></a>cost-single | 2.41 µs | 2.41 µs | 2.41 µs | median | 1 |
| <a id="cost-vote-t17-n25-f8-group-costs"></a>cost-vote | 1.96 µs | 1.96 µs | 1.96 µs | median | 1 |
| <a id="cost-votes-t17-n25-f8-group-costs"></a>cost-votes | 0.942 µs | 0.942 µs | 0.942 µs | median | 1 |

<a id="t17-n25-f8-library-ml-dsa-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = ml-dsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-ml-dsa-keys-cached-threads1"></a>verify-time | 1.81 ms | 1.81 ms | 1.82 ms | median | 124 |
| <a id="wall-form-notarization-t17-n25-f8-library-ml-dsa-keys-cached-threads1"></a>wall-form-notarization | 1.82 ms | 1.82 ms | 1.82 ms | median | 124 |

<a id="t17-n25-f8-library-ml-dsa-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = ml-dsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-ml-dsa-keys-cached-threads4"></a>verify-time | 572 µs | 571 µs | 573 µs | median | 496 |
| <a id="wall-form-notarization-t17-n25-f8-library-ml-dsa-keys-cached-threads4"></a>wall-form-notarization | 577 µs | 576 µs | 579 µs | median | 496 |

<a id="t17-n25-f8-library-ml-dsa-keys-cached"></a>

## t = 17, n = 25, f = 8, library = ml-dsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-ml-dsa-keys-cached"></a>cpu-verify-vote | 106 µs | 106 µs | 107 µs | median | 1984 |

<a id="t17-n25-f8-library-mldsa-keys-cached-threads1"></a>

## t = 17, n = 25, f = 8, library = mldsa, keys = cached, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-mldsa-keys-cached-threads1"></a>verify-time | 497 µs | 497 µs | 498 µs | median | 496 |
| <a id="wall-form-notarization-t17-n25-f8-library-mldsa-keys-cached-threads1"></a>wall-form-notarization | 507 µs | 507 µs | 508 µs | median | 496 |

<a id="t17-n25-f8-library-mldsa-keys-cached-threads4"></a>

## t = 17, n = 25, f = 8, library = mldsa, keys = cached, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-mldsa-keys-cached-threads4"></a>verify-time | 178 µs | 178 µs | 180 µs | median | 992 |
| <a id="wall-form-notarization-t17-n25-f8-library-mldsa-keys-cached-threads4"></a>wall-form-notarization | 186 µs | 185 µs | 186 µs | median | 992 |

<a id="t17-n25-f8-library-mldsa-keys-cached"></a>

## t = 17, n = 25, f = 8, library = mldsa, keys = cached

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-mldsa-keys-cached"></a>cpu-verify-vote | 29.5 µs | 29.4 µs | 29.6 µs | median | 7936 |

<a id="t17-n25-f8-variant-simplex-keys-cached"></a>

## t = 17, n = 25, f = 8, variant = simplex, keys = cached

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t17-n25-f8-variant-simplex-keys-cached"></a>cpu-form-finalization | 574 µs | 562 µs | 593 µs | median | 31 |
| <a id="cpu-form-notarization-t17-n25-f8-variant-simplex-keys-cached"></a>cpu-form-notarization | 540 µs | 530 µs | 554 µs | median | 31 |
| <a id="cpu-view-t17-n25-f8-variant-simplex-keys-cached"></a>cpu-view | 2.3 ms | 2.23 ms | 2.38 ms | median | 31 |
| <a id="verify-time-t17-n25-f8-variant-simplex-keys-cached"></a>verify-time | 496 µs | 493 µs | 509 µs | median | 31 |

<a id="t17-n25-f8-library-aws-lc-keys-parsed-threads1"></a>

## t = 17, n = 25, f = 8, library = aws-lc, keys = parsed, threads = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-aws-lc-keys-parsed-threads1"></a>verify-time | 883 µs | 882 µs | 884 µs | median | 248 |
| <a id="wall-form-notarization-t17-n25-f8-library-aws-lc-keys-parsed-threads1"></a>wall-form-notarization | 890 µs | 889 µs | 891 µs | median | 248 |

<a id="t17-n25-f8-library-aws-lc-keys-parsed-threads4"></a>

## t = 17, n = 25, f = 8, library = aws-lc, keys = parsed, threads = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f8-library-aws-lc-keys-parsed-threads4"></a>verify-time | 292 µs | 292 µs | 293 µs | median | 992 |
| <a id="wall-form-notarization-t17-n25-f8-library-aws-lc-keys-parsed-threads4"></a>wall-form-notarization | 301 µs | 300 µs | 302 µs | median | 992 |

<a id="t17-n25-f8-library-aws-lc-keys-parsed"></a>

## t = 17, n = 25, f = 8, library = aws-lc, keys = parsed

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-verify-vote-t17-n25-f8-library-aws-lc-keys-parsed"></a>cpu-verify-vote | 52.1 µs | 52 µs | 52.1 µs | median | 3968 |

<a id="t17-n25-f8-library-aws-lc-signs-mldsa"></a>

## t = 17, n = 25, f = 8, library = aws-lc, signs = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-sign-vote-t17-n25-f8-library-aws-lc-signs-mldsa"></a>cpu-sign-vote | 606 µs | 529 µs | 682 µs | median | 496 |

<a id="t17-n25-f8-library-aws-lc"></a>

## t = 17, n = 25, f = 8, library = aws-lc

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-aws-lc"></a>cert-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-aws-lc"></a>cpu-assemble | 3.4 µs | 3.39 µs | 3.4 µs | median | 63488 |
| <a id="verify-time-known-t17-n25-f8-library-aws-lc"></a>verify-time-known | 8.79 µs | 8.78 µs | 8.8 µs | median | 31744 |
| <a id="vote-bytes-t17-n25-f8-library-aws-lc"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t17-n25-f8-library-ml-dsa"></a>

## t = 17, n = 25, f = 8, library = ml-dsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-ml-dsa"></a>cert-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-ml-dsa"></a>cpu-assemble | 3.35 µs | 3.35 µs | 3.36 µs | median | 63488 |
| <a id="cpu-sign-vote-t17-n25-f8-library-ml-dsa"></a>cpu-sign-vote | 1.92 ms | 1.57 ms | 2.3 ms | median | 124 |
| <a id="verify-time-known-t17-n25-f8-library-ml-dsa"></a>verify-time-known | 8.75 µs | 8.74 µs | 8.76 µs | median | 31744 |
| <a id="vote-bytes-t17-n25-f8-library-ml-dsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t17-n25-f8-library-mldsa"></a>

## t = 17, n = 25, f = 8, library = mldsa

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-library-mldsa"></a>cert-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="cpu-assemble-t17-n25-f8-library-mldsa"></a>cpu-assemble | 3.27 µs | 3.26 µs | 3.27 µs | median | 63488 |
| <a id="cpu-sign-vote-t17-n25-f8-library-mldsa"></a>cpu-sign-vote | 570 µs | 496 µs | 645 µs | median | 496 |
| <a id="verify-time-known-t17-n25-f8-library-mldsa"></a>verify-time-known | 7.3 µs | 7.29 µs | 7.3 µs | median | 31744 |
| <a id="vote-bytes-t17-n25-f8-library-mldsa"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t17-n25-f8-variant-simplex"></a>

## t = 17, n = 25, f = 8, variant = simplex

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cert-bytes-t17-n25-f8-variant-simplex"></a>cert-bytes | 56.3 kB | 56.3 kB | 56.3 kB | mean | 1 |
| <a id="cpu-sign-vote-t17-n25-f8-variant-simplex"></a>cpu-sign-vote | 588 µs | 532 µs | 653 µs | median | 1054 |
| <a id="vote-bytes-t17-n25-f8-variant-simplex"></a>vote-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

## Settings in the other parts

- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late)
- <a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = real, library = plain, group = real](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-real-library-plain-group-real)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = kept, warm-ms = 60000, span-ms = 20000, group = loss](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-kept-warm-ms60000-span-ms20000-group-loss)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked)
- <a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>[t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked](list-certificate-2.md#t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked)
- <a id="t25-n37-f12-group-costs"></a>[t = 25, n = 37, f = 12, group = costs](list-certificate-2.md#t25-n37-f12-group-costs)
- <a id="t25-n37-f12-library-ml-dsa-keys-cached-threads1"></a>[t = 25, n = 37, f = 12, library = ml-dsa, keys = cached, threads = 1](list-certificate-2.md#t25-n37-f12-library-ml-dsa-keys-cached-threads1)
- <a id="t25-n37-f12-library-ml-dsa-keys-cached-threads4"></a>[t = 25, n = 37, f = 12, library = ml-dsa, keys = cached, threads = 4](list-certificate-2.md#t25-n37-f12-library-ml-dsa-keys-cached-threads4)
- <a id="t25-n37-f12-library-ml-dsa-keys-cached"></a>[t = 25, n = 37, f = 12, library = ml-dsa, keys = cached](list-certificate-2.md#t25-n37-f12-library-ml-dsa-keys-cached)
- <a id="t25-n37-f12-library-mldsa-keys-cached-threads1"></a>[t = 25, n = 37, f = 12, library = mldsa, keys = cached, threads = 1](list-certificate-2.md#t25-n37-f12-library-mldsa-keys-cached-threads1)
- <a id="t25-n37-f12-library-mldsa-keys-cached-threads4"></a>[t = 25, n = 37, f = 12, library = mldsa, keys = cached, threads = 4](list-certificate-2.md#t25-n37-f12-library-mldsa-keys-cached-threads4)
- <a id="t25-n37-f12-library-mldsa-keys-cached"></a>[t = 25, n = 37, f = 12, library = mldsa, keys = cached](list-certificate-2.md#t25-n37-f12-library-mldsa-keys-cached)
- <a id="t25-n37-f12-variant-simplex-keys-cached"></a>[t = 25, n = 37, f = 12, variant = simplex, keys = cached](list-certificate-2.md#t25-n37-f12-variant-simplex-keys-cached)
- <a id="t25-n37-f12-library-aws-lc-keys-parsed-threads1"></a>[t = 25, n = 37, f = 12, library = aws-lc, keys = parsed, threads = 1](list-certificate-2.md#t25-n37-f12-library-aws-lc-keys-parsed-threads1)
- <a id="t25-n37-f12-library-aws-lc-keys-parsed-threads4"></a>[t = 25, n = 37, f = 12, library = aws-lc, keys = parsed, threads = 4](list-certificate-2.md#t25-n37-f12-library-aws-lc-keys-parsed-threads4)
- <a id="t25-n37-f12-library-aws-lc-keys-parsed"></a>[t = 25, n = 37, f = 12, library = aws-lc, keys = parsed](list-certificate-2.md#t25-n37-f12-library-aws-lc-keys-parsed)
- <a id="t25-n37-f12-library-aws-lc-signs-mldsa"></a>[t = 25, n = 37, f = 12, library = aws-lc, signs = mldsa](list-certificate-2.md#t25-n37-f12-library-aws-lc-signs-mldsa)
- <a id="t25-n37-f12-library-aws-lc"></a>[t = 25, n = 37, f = 12, library = aws-lc](list-certificate-2.md#t25-n37-f12-library-aws-lc)
- <a id="t25-n37-f12-library-ml-dsa"></a>[t = 25, n = 37, f = 12, library = ml-dsa](list-certificate-2.md#t25-n37-f12-library-ml-dsa)
- <a id="t25-n37-f12-library-mldsa"></a>[t = 25, n = 37, f = 12, library = mldsa](list-certificate-2.md#t25-n37-f12-library-mldsa)
- <a id="t25-n37-f12-variant-simplex"></a>[t = 25, n = 37, f = 12, variant = simplex](list-certificate-2.md#t25-n37-f12-variant-simplex)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 1000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block1000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, idle-from-ms = 90000, warm-ms = 150000, span-ms = 30000, group = stress](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-idle-from-ms90000-warm-ms150000-span-ms30000-group-stress)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 10000, span-ms = 30000, group = stress](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms10000-span-ms30000-group-stress)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = ml-dsa, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 10000, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit10000-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>[t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, span-ms = 20000, group = locked](list-certificate-2.md#t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked)
- <a id="t34-n50-f16-group-costs"></a>[t = 34, n = 50, f = 16, group = costs](list-certificate-2.md#t34-n50-f16-group-costs)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 1000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm1000-warm-ms120000-span-ms60000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, loss-ppm = 10000, warm-ms = 120000, span-ms = 60000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-loss-ppm10000-warm-ms120000-span-ms60000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, window = linux, warm-ms = 20000, span-ms = 20000, group = loss](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-window-linux-warm-ms20000-span-ms20000-group-loss)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late)
- <a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 1, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores1-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = off, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-off-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 100, cores = 2, relay = on, fault = calm, clock = table, library = plain, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit100-cores2-relay-on-fault-calm-clock-table-library-plain-span-ms20000-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 2, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms2-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, slow-ms = 5, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-slow-ms5-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = flood, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-flood-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = late, clock = table, library = plain, warm-ms = 60000, span-ms = 40000, group = late](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-late-clock-table-library-plain-warm-ms60000-span-ms40000-group-late)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = mute, clock = table, library = plain, warm-ms = 8000, span-ms = 60000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-mute-clock-table-library-plain-warm-ms8000-span-ms60000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-table-library-plain-warm-ms8000-span-ms20000-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = table, library = plain, warm-ms = 8000, span-ms = 20000, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-table-library-plain-warm-ms8000-span-ms20000-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = stop, clock = table, library = plain, warm-ms = 8000, span-ms = 30000, group = stress](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-stop-clock-table-library-plain-warm-ms8000-span-ms30000-group-stress)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 4, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores4-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>[t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed](list-certificate-2.md#t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed)
- <a id="t43-n64-f21-group-costs"></a>[t = 43, n = 64, f = 21, group = costs](list-certificate-2.md#t43-n64-f21-group-costs)
- <a id="t43-n64-f21-library-ml-dsa-keys-cached-threads1"></a>[t = 43, n = 64, f = 21, library = ml-dsa, keys = cached, threads = 1](list-certificate-2.md#t43-n64-f21-library-ml-dsa-keys-cached-threads1)
- <a id="t43-n64-f21-library-ml-dsa-keys-cached-threads4"></a>[t = 43, n = 64, f = 21, library = ml-dsa, keys = cached, threads = 4](list-certificate-2.md#t43-n64-f21-library-ml-dsa-keys-cached-threads4)
- <a id="t43-n64-f21-library-ml-dsa-keys-cached"></a>[t = 43, n = 64, f = 21, library = ml-dsa, keys = cached](list-certificate-2.md#t43-n64-f21-library-ml-dsa-keys-cached)
- <a id="t43-n64-f21-library-mldsa-keys-cached-threads1"></a>[t = 43, n = 64, f = 21, library = mldsa, keys = cached, threads = 1](list-certificate-2.md#t43-n64-f21-library-mldsa-keys-cached-threads1)
- <a id="t43-n64-f21-library-mldsa-keys-cached-threads4"></a>[t = 43, n = 64, f = 21, library = mldsa, keys = cached, threads = 4](list-certificate-2.md#t43-n64-f21-library-mldsa-keys-cached-threads4)
- <a id="t43-n64-f21-library-mldsa-keys-cached"></a>[t = 43, n = 64, f = 21, library = mldsa, keys = cached](list-certificate-2.md#t43-n64-f21-library-mldsa-keys-cached)
- <a id="t43-n64-f21-variant-simplex-keys-cached"></a>[t = 43, n = 64, f = 21, variant = simplex, keys = cached](list-certificate-2.md#t43-n64-f21-variant-simplex-keys-cached)
- <a id="t43-n64-f21-library-aws-lc-keys-parsed-threads1"></a>[t = 43, n = 64, f = 21, library = aws-lc, keys = parsed, threads = 1](list-certificate-2.md#t43-n64-f21-library-aws-lc-keys-parsed-threads1)
- <a id="t43-n64-f21-library-aws-lc-keys-parsed-threads4"></a>[t = 43, n = 64, f = 21, library = aws-lc, keys = parsed, threads = 4](list-certificate-2.md#t43-n64-f21-library-aws-lc-keys-parsed-threads4)
- <a id="t43-n64-f21-library-aws-lc-keys-parsed"></a>[t = 43, n = 64, f = 21, library = aws-lc, keys = parsed](list-certificate-2.md#t43-n64-f21-library-aws-lc-keys-parsed)
- <a id="t43-n64-f21-library-aws-lc-signs-mldsa"></a>[t = 43, n = 64, f = 21, library = aws-lc, signs = mldsa](list-certificate-2.md#t43-n64-f21-library-aws-lc-signs-mldsa)
- <a id="t43-n64-f21-library-aws-lc"></a>[t = 43, n = 64, f = 21, library = aws-lc](list-certificate-2.md#t43-n64-f21-library-aws-lc)
- <a id="t43-n64-f21-library-ml-dsa"></a>[t = 43, n = 64, f = 21, library = ml-dsa](list-certificate-2.md#t43-n64-f21-library-ml-dsa)
- <a id="t43-n64-f21-library-mldsa"></a>[t = 43, n = 64, f = 21, library = mldsa](list-certificate-2.md#t43-n64-f21-library-mldsa)
- <a id="t43-n64-f21-variant-simplex"></a>[t = 43, n = 64, f = 21, variant = simplex](list-certificate-2.md#t43-n64-f21-variant-simplex)
- <a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table"></a>[t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = ml-dsa, group = table](list-certificate-2.md#t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-ml-dsa-group-table)
- <a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table"></a>[t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = off, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-off-fault-calm-clock-table-library-plain-group-table)
- <a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table"></a>[t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = table, library = plain, group = table](list-certificate-2.md#t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-table-library-plain-group-table)
- <a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>[t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked](list-certificate-2.md#t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked)
- <a id="t67-n100-f33-group-costs"></a>[t = 67, n = 100, f = 33, group = costs](list-certificate-2.md#t67-n100-f33-group-costs)
- <a id="t67-n100-f33-library-ml-dsa-keys-cached-threads1"></a>[t = 67, n = 100, f = 33, library = ml-dsa, keys = cached, threads = 1](list-certificate-2.md#t67-n100-f33-library-ml-dsa-keys-cached-threads1)
- <a id="t67-n100-f33-library-ml-dsa-keys-cached-threads4"></a>[t = 67, n = 100, f = 33, library = ml-dsa, keys = cached, threads = 4](list-certificate-2.md#t67-n100-f33-library-ml-dsa-keys-cached-threads4)
- <a id="t67-n100-f33-library-ml-dsa-keys-cached"></a>[t = 67, n = 100, f = 33, library = ml-dsa, keys = cached](list-certificate-2.md#t67-n100-f33-library-ml-dsa-keys-cached)
- <a id="t67-n100-f33-library-mldsa-keys-cached-threads1"></a>[t = 67, n = 100, f = 33, library = mldsa, keys = cached, threads = 1](list-certificate-2.md#t67-n100-f33-library-mldsa-keys-cached-threads1)
- <a id="t67-n100-f33-library-mldsa-keys-cached-threads4"></a>[t = 67, n = 100, f = 33, library = mldsa, keys = cached, threads = 4](list-certificate-2.md#t67-n100-f33-library-mldsa-keys-cached-threads4)
- <a id="t67-n100-f33-library-mldsa-keys-cached"></a>[t = 67, n = 100, f = 33, library = mldsa, keys = cached](list-certificate-2.md#t67-n100-f33-library-mldsa-keys-cached)
- <a id="t67-n100-f33-variant-simplex-keys-cached"></a>[t = 67, n = 100, f = 33, variant = simplex, keys = cached](list-certificate-2.md#t67-n100-f33-variant-simplex-keys-cached)
- <a id="t67-n100-f33-library-aws-lc-keys-parsed-threads1"></a>[t = 67, n = 100, f = 33, library = aws-lc, keys = parsed, threads = 1](list-certificate-2.md#t67-n100-f33-library-aws-lc-keys-parsed-threads1)
- <a id="t67-n100-f33-library-aws-lc-keys-parsed-threads4"></a>[t = 67, n = 100, f = 33, library = aws-lc, keys = parsed, threads = 4](list-certificate-2.md#t67-n100-f33-library-aws-lc-keys-parsed-threads4)
- <a id="t67-n100-f33-library-aws-lc-keys-parsed"></a>[t = 67, n = 100, f = 33, library = aws-lc, keys = parsed](list-certificate-2.md#t67-n100-f33-library-aws-lc-keys-parsed)
- <a id="t67-n100-f33-library-aws-lc-signs-mldsa"></a>[t = 67, n = 100, f = 33, library = aws-lc, signs = mldsa](list-certificate-2.md#t67-n100-f33-library-aws-lc-signs-mldsa)
- <a id="t67-n100-f33-library-aws-lc"></a>[t = 67, n = 100, f = 33, library = aws-lc](list-certificate-2.md#t67-n100-f33-library-aws-lc)
- <a id="t67-n100-f33-library-ml-dsa"></a>[t = 67, n = 100, f = 33, library = ml-dsa](list-certificate-2.md#t67-n100-f33-library-ml-dsa)
- <a id="t67-n100-f33-library-mldsa"></a>[t = 67, n = 100, f = 33, library = mldsa](list-certificate-2.md#t67-n100-f33-library-mldsa)
- <a id="t67-n100-f33-variant-simplex"></a>[t = 67, n = 100, f = 33, variant = simplex](list-certificate-2.md#t67-n100-f33-variant-simplex)
- <a id="t67-n100-f66-library-mldsa-keys-cached"></a>[t = 67, n = 100, f = 66, library = mldsa, keys = cached](list-certificate-2.md#t67-n100-f66-library-mldsa-keys-cached)
- <a id="t67-n100-f66-library-vector-messages-each-keys-cached"></a>[t = 67, n = 100, f = 66, library = vector, messages = each, keys = cached](list-certificate-2.md#t67-n100-f66-library-vector-messages-each-keys-cached)
- <a id="t67-n100-f66-library-vector-messages-one-keys-cached"></a>[t = 67, n = 100, f = 66, library = vector, messages = one, keys = cached](list-certificate-2.md#t67-n100-f66-library-vector-messages-one-keys-cached)
- <a id="t67-n100-f66-library-aws-lc"></a>[t = 67, n = 100, f = 66, library = aws-lc](list-certificate-2.md#t67-n100-f66-library-aws-lc)
- <a id="t67-n100-f66-library-vector-messages-each"></a>[t = 67, n = 100, f = 66, library = vector, messages = each](list-certificate-2.md#t67-n100-f66-library-vector-messages-each)
- <a id="t67-n100-f66-library-vector-messages-one"></a>[t = 67, n = 100, f = 66, library = vector, messages = one](list-certificate-2.md#t67-n100-f66-library-vector-messages-one)
- <a id="t171-n256-f170-library-mldsa-keys-cached"></a>[t = 171, n = 256, f = 170, library = mldsa, keys = cached](list-certificate-2.md#t171-n256-f170-library-mldsa-keys-cached)
- <a id="t171-n256-f170-library-vector-messages-each-keys-cached"></a>[t = 171, n = 256, f = 170, library = vector, messages = each, keys = cached](list-certificate-2.md#t171-n256-f170-library-vector-messages-each-keys-cached)
- <a id="t171-n256-f170-library-vector-messages-one-keys-cached"></a>[t = 171, n = 256, f = 170, library = vector, messages = one, keys = cached](list-certificate-2.md#t171-n256-f170-library-vector-messages-one-keys-cached)
- <a id="t171-n256-f170-library-aws-lc"></a>[t = 171, n = 256, f = 170, library = aws-lc](list-certificate-2.md#t171-n256-f170-library-aws-lc)
- <a id="t171-n256-f170-library-vector-messages-each"></a>[t = 171, n = 256, f = 170, library = vector, messages = each](list-certificate-2.md#t171-n256-f170-library-vector-messages-each)
- <a id="t171-n256-f170-library-vector-messages-one"></a>[t = 171, n = 256, f = 170, library = vector, messages = one](list-certificate-2.md#t171-n256-f170-library-vector-messages-one)
- <a id="t683-n1024-f682-library-mldsa-keys-cached"></a>[t = 683, n = 1024, f = 682, library = mldsa, keys = cached](list-certificate-2.md#t683-n1024-f682-library-mldsa-keys-cached)
- <a id="t683-n1024-f682-library-vector-messages-each-keys-cached"></a>[t = 683, n = 1024, f = 682, library = vector, messages = each, keys = cached](list-certificate-2.md#t683-n1024-f682-library-vector-messages-each-keys-cached)
- <a id="t683-n1024-f682-library-vector-messages-one-keys-cached"></a>[t = 683, n = 1024, f = 682, library = vector, messages = one, keys = cached](list-certificate-2.md#t683-n1024-f682-library-vector-messages-one-keys-cached)
- <a id="t683-n1024-f682-library-aws-lc"></a>[t = 683, n = 1024, f = 682, library = aws-lc](list-certificate-2.md#t683-n1024-f682-library-aws-lc)
- <a id="t683-n1024-f682-library-vector-messages-each"></a>[t = 683, n = 1024, f = 682, library = vector, messages = each](list-certificate-2.md#t683-n1024-f682-library-vector-messages-each)
- <a id="t683-n1024-f682-library-vector-messages-one"></a>[t = 683, n = 1024, f = 682, library = vector, messages = one](list-certificate-2.md#t683-n1024-f682-library-vector-messages-one)
- <a id="t4032-n4032-f4031-library-mldsa-keys-cached"></a>[t = 4032, n = 4032, f = 4031, library = mldsa, keys = cached](list-certificate-2.md#t4032-n4032-f4031-library-mldsa-keys-cached)
- <a id="t4032-n4032-f4031-library-vector-messages-each-keys-cached"></a>[t = 4032, n = 4032, f = 4031, library = vector, messages = each, keys = cached](list-certificate-2.md#t4032-n4032-f4031-library-vector-messages-each-keys-cached)
- <a id="t4032-n4032-f4031-library-vector-messages-one-keys-cached"></a>[t = 4032, n = 4032, f = 4031, library = vector, messages = one, keys = cached](list-certificate-2.md#t4032-n4032-f4031-library-vector-messages-one-keys-cached)
- <a id="t4032-n4032-f4031-library-aws-lc"></a>[t = 4032, n = 4032, f = 4031, library = aws-lc](list-certificate-2.md#t4032-n4032-f4031-library-aws-lc)
- <a id="t4032-n4032-f4031-library-vector-messages-each"></a>[t = 4032, n = 4032, f = 4031, library = vector, messages = each](list-certificate-2.md#t4032-n4032-f4031-library-vector-messages-each)
- <a id="t4032-n4032-f4031-library-vector-messages-one"></a>[t = 4032, n = 4032, f = 4031, library = vector, messages = one](list-certificate-2.md#t4032-n4032-f4031-library-vector-messages-one)
- <a id="t10923-n16128-f10922-library-mldsa-keys-cached"></a>[t = 10923, n = 16128, f = 10922, library = mldsa, keys = cached](list-certificate-2.md#t10923-n16128-f10922-library-mldsa-keys-cached)
- <a id="t10923-n16128-f10922-library-vector-messages-each-keys-cached"></a>[t = 10923, n = 16128, f = 10922, library = vector, messages = each, keys = cached](list-certificate-2.md#t10923-n16128-f10922-library-vector-messages-each-keys-cached)
- <a id="t10923-n16128-f10922-library-vector-messages-one-keys-cached"></a>[t = 10923, n = 16128, f = 10922, library = vector, messages = one, keys = cached](list-certificate-2.md#t10923-n16128-f10922-library-vector-messages-one-keys-cached)
- <a id="t10923-n16128-f10922-library-aws-lc"></a>[t = 10923, n = 16128, f = 10922, library = aws-lc](list-certificate-2.md#t10923-n16128-f10922-library-aws-lc)
- <a id="t10923-n16128-f10922-library-vector-messages-each"></a>[t = 10923, n = 16128, f = 10922, library = vector, messages = each](list-certificate-2.md#t10923-n16128-f10922-library-vector-messages-each)
- <a id="t10923-n16128-f10922-library-vector-messages-one"></a>[t = 10923, n = 16128, f = 10922, library = vector, messages = one](list-certificate-2.md#t10923-n16128-f10922-library-vector-messages-one)
