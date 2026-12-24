# Measured costs: ML-DSA identities

See the [page](../../ideas/chain/commonware.md), [specification](../../specs/pq-links.md), [chain-links](../../commonware/links), [chain-sim](../../commonware/sim).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh chain-links` | measured, 4 | `02dc2f9350b0` (changed since) |  |
| <a id="run-2"></a>2 | `taskset -c 0-23 bash code/bench.sh chain-sim group=real 3-of-4 7-of-10` | measured, 24 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 17-of-25 3-of-4 7-of-10` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-55 bash code/bench.sh chain-sim group=real 17-of-25` | measured, 56 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-5"></a>5 | `taskset -c 0-79 bash code/bench.sh chain-sim group=real 25-of-37` | measured, 80 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-3 bash code/bench.sh chain-sim group=timed 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |

<a id="identity-ed25519"></a>

## identity = ed25519

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ed25519"></a>name-bytes | 32 B | 32 B | 32 B | mean | 1 |
| <a id="signature-bytes-identity-ed25519"></a>signature-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="verify-time-identity-ed25519"></a>verify-time | 47.5 µs | 47.4 µs | 47.5 µs | median | 3968 |

<a id="identity-ml-dsa-44-named"></a>

## identity = ml-dsa-44-named

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ml-dsa-44-named"></a>name-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="signature-bytes-identity-ml-dsa-44-named"></a>signature-bytes | 3.73 kB | 3.73 kB | 3.73 kB | mean | 1 |
| <a id="verify-time-identity-ml-dsa-44-named"></a>verify-time | 71.1 µs | 71 µs | 71.2 µs | median | 3968 |

<a id="identity-ml-dsa-65"></a>

## identity = ml-dsa-65

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ml-dsa-65"></a>name-bytes | 1.95 kB | 1.95 kB | 1.95 kB | mean | 1 |
| <a id="signature-bytes-identity-ml-dsa-65"></a>signature-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-identity-ml-dsa-65"></a>verify-time | 102 µs | 102 µs | 102 µs | median | 1984 |

<a id="identity-ml-dsa-65-named"></a>

## identity = ml-dsa-65-named

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ml-dsa-65-named"></a>name-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="signature-bytes-identity-ml-dsa-65-named"></a>signature-bytes | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-identity-ml-dsa-65-named"></a>verify-time | 107 µs | 107 µs | 107 µs | median | 1984 |

<a id="identity-ml-dsa-87"></a>

## identity = ml-dsa-87

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ml-dsa-87"></a>name-bytes | 2.59 kB | 2.59 kB | 2.59 kB | mean | 1 |
| <a id="signature-bytes-identity-ml-dsa-87"></a>signature-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-identity-ml-dsa-87"></a>verify-time | 160 µs | 160 µs | 160 µs | median | 992 |

<a id="identity-ml-dsa-87-named"></a>

## identity = ml-dsa-87-named

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="name-bytes-identity-ml-dsa-87-named"></a>name-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="signature-bytes-identity-ml-dsa-87-named"></a>signature-bytes | 7.22 kB | 7.22 kB | 7.22 kB | mean | 1 |
| <a id="verify-time-identity-ml-dsa-87-named"></a>verify-time | 166 µs | 166 µs | 167 µs | median | 992 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9.52 | 9.52 | 9.53 | median | 286 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 1.25 | 1.25 | 1.25 | median | 286 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 95.7 kB | 95.6 kB | 95.7 kB | median | 286 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 75 kB | 74.9 kB | 75 kB | median | 286 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 527 B | 527 B | 528 B | median | 286 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 20.2 kB | 20.1 kB | 20.2 kB | median | 286 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.595 | 0.576 | 0.609 | median | 286 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 3.47 ms | 3.44 ms | 3.73 ms | median | 286 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.983 | 0.982 | 0.984 | median | 286 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 286 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 96.2 kB | 96.1 kB | 96.2 kB | median | 286 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 156 ms | 156 ms | 156 ms | median | 286 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 158 ms | 158 ms | 158 ms | median | 286 |
| <a id="link-lateness-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 3.04 µs | 3.03 µs | 3.34 µs | median | 286 |
| <a id="pinned-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 286 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 9.59 | 9.58 | 9.59 | median | 288 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 1.25 | 1.25 | 1.25 | median | 288 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 96 kB | 95.9 kB | 96 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 75.2 kB | 75.2 kB | 75.3 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 529 B | 529 B | 530 B | median | 288 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 20.2 kB | 20.2 kB | 20.2 kB | median | 288 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.469 | 0.465 | 0.469 | median | 288 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 2.41 ms | 2.39 ms | 2.42 ms | median | 288 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.982 | 0.982 | 0.982 | median | 288 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 288 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 96.5 kB | 96.4 kB | 96.5 kB | median | 288 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 155 ms | 155 ms | 155 ms | median | 288 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 156 ms | 156 ms | 157 ms | median | 288 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 9 | 8.99 | 9.01 | median | 270 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 1.6 | 1.6 | 1.61 | median | 270 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 152 kB | 152 kB | 152 kB | median | 270 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 90.1 kB | 90.1 kB | 90.2 kB | median | 270 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 1.6 kB | 1.6 kB | 1.61 kB | median | 270 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 60.5 kB | 60.5 kB | 60.6 kB | median | 270 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.55 | 0.536 | 0.567 | median | 270 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 4.76 ms | 4.65 ms | 4.87 ms | median | 270 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.977 | 0.976 | 0.978 | median | 270 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 270 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 270 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 162 ms | 162 ms | 162 ms | median | 270 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 165 ms | 164 ms | 165 ms | median | 270 |
| <a id="link-lateness-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 2.76 µs | 2.75 µs | 2.82 µs | median | 270 |
| <a id="pinned-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 270 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 9.08 | 9.08 | 9.08 | median | 272 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 1.6 | 1.6 | 1.6 | median | 272 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 153 kB | 152 kB | 153 kB | median | 272 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 90.4 kB | 90.3 kB | 90.4 kB | median | 272 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 1.61 kB | 1.61 kB | 1.61 kB | median | 272 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 60.6 kB | 60.5 kB | 60.7 kB | median | 272 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.448 | 0.446 | 0.45 | median | 272 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 3.22 ms | 3.22 ms | 3.26 ms | median | 272 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.974 | 0.974 | 0.975 | median | 272 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.02 | 1.01 | 1.02 | median | 272 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 154 kB | 154 kB | 154 kB | median | 272 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 161 ms | 161 ms | 161 ms | median | 272 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 272 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 8.01 | 8.01 | 8.02 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 2.42 | 2.42 | 2.43 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 263 kB | 262 kB | 264 kB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 97.1 kB | 96.5 kB | 97.1 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 4.38 kB | 4.37 kB | 4.39 kB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.511 | 0.494 | 0.512 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 7.46 ms | 7.42 ms | 7.55 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.958 | 0.957 | 0.958 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.02 | 1.02 | 1.03 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 267 kB | 267 kB | 267 kB | median | 240 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 176 ms | 176 ms | 176 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 178 ms | 178 ms | 178 ms | median | 240 |
| <a id="link-lateness-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 12.2 µs | 11.8 µs | 12.8 µs | median | 240 |
| <a id="pinned-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 240 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 8.08 | 8.08 | 8.09 | median | 243 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 2.4 | 2.4 | 2.41 | median | 243 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 262 kB | 262 kB | 262 kB | median | 243 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 96.3 kB | 96.3 kB | 96.4 kB | median | 243 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 4.38 kB | 4.38 kB | 4.38 kB | median | 243 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 162 kB | 162 kB | 162 kB | median | 243 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.443 | 0.442 | 0.444 | median | 243 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 5.7 ms | 5.7 ms | 5.72 ms | median | 243 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.957 | 0.957 | 0.957 | median | 243 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 243 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 266 kB | 266 kB | 266 kB | median | 243 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 175 ms | 175 ms | 175 ms | median | 243 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 176 ms | 176 ms | 176 ms | median | 243 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = real, library = plain, group = real

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>block-rate | 7.31 | 7.3 | 7.31 | median | 219 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes | 2.97 | 2.97 | 2.98 | median | 219 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block | 346 kB | 346 kB | 348 kB | median | 219 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-blocks | 97.5 kB | 97.4 kB | 98.1 kB | median | 219 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-certificates | 6.65 kB | 6.64 kB | 6.65 kB | median | 219 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-bytes-block-votes | 242 kB | 242 kB | 243 kB | median | 219 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu | 0.53 | 0.527 | 0.533 | median | 219 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-cpu-block | 10.3 ms | 10.3 ms | 10.3 ms | median | 219 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-latency | 0.948 | 0.948 | 0.948 | median | 219 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 219 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>chain-wire-block | 352 kB | 352 kB | 353 kB | median | 219 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality | 188 ms | 188 ms | 188 ms | median | 219 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>finality-p99 | 192 ms | 192 ms | 192 ms | median | 219 |
| <a id="link-lateness-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>link-lateness | 33.5 µs | 33.2 µs | 33.9 µs | median | 219 |
| <a id="pinned-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-real-library-plain-group-real"></a>pinned | 1 | 1 | 1 | median | 219 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = timed

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>block-rate | 7.43 | 7.43 | 7.43 | median | 222 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes | 2.99 | 2.98 | 2.99 | median | 222 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block | 348 kB | 346 kB | 348 kB | median | 222 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-blocks | 98.4 kB | 97.7 kB | 98.4 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-certificates | 6.64 kB | 6.62 kB | 6.64 kB | median | 222 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-bytes-block-votes | 243 kB | 242 kB | 243 kB | median | 222 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu | 0.464 | 0.462 | 0.465 | median | 222 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-cpu-block | 7.86 ms | 7.83 ms | 7.87 ms | median | 222 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-latency | 0.949 | 0.948 | 0.949 | median | 222 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 222 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>chain-wire-block | 353 kB | 352 kB | 353 kB | median | 222 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality | 186 ms | 186 ms | 186 ms | median | 222 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-timed"></a>finality-p99 | 187 ms | 187 ms | 187 ms | median | 222 |
