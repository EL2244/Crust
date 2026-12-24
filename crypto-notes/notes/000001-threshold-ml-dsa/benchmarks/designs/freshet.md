# Measured costs: Freshet

Rows on votes and on a simulated chain take sessions from an ideal dealer, and the preparation has its own rows. Under parcels = direct a member hosts the coordinator of a session, and the member rows omit what it sends in that role, which appears only in the coordinator rows. See the [page](../../ideas/chain/freshet.md), [freshet](../../code/freshet), [chain-sim](../../commonware/sim), [chain-locked](../../commonware/locked).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

Costs of this design: *link-time-session*: from the invitation to the last card on simulated links, with no time for computing.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh freshet` | measured, 8 | `34c2ec33ee58` |  |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 3-of-4 7-of-10 17-of-25 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 3-of-4 7-of-10` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-4"></a>4 | `taskset -c 0-3 bash code/bench.sh chain-locked` | measured, 4 | `800390df55d7` |  |
| <a id="run-5"></a>5 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 17-of-25` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-6"></a>6 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 25-of-37` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-7"></a>7 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 34-of-50` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-8"></a>8 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-9"></a>9 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 43-of-64` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-10"></a>10 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=1000 67-of-100` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-11"></a>11 | `taskset -c 0-3 bash code/bench.sh chain-sim group=locked block=100000 67-of-100` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |

<a id="shifts8192"></a>

## shifts = 8192

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-steer-shifts8192"></a>cpu-steer | 1.07 ms | 1.07 ms | 1.07 ms | median | 248 |

<a id="t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.83 | 9.83 | 9.84 | median | 296 |
| <a id="chain-bytes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 7.85 | 7.84 | 7.87 | median | 296 |
| <a id="chain-bytes-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 19 kB | 19 kB | 19.1 kB | median | 296 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 854 B | 853 B | 854 B | median | 296 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 525 B | 524 B | 526 B | median | 296 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 17.6 kB | 17.6 kB | 17.7 kB | median | 296 |
| <a id="chain-cpu-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.338 | 0.335 | 0.339 | median | 296 |
| <a id="chain-cpu-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 1.65 ms | 1.64 ms | 1.66 ms | median | 296 |
| <a id="chain-latency-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.975 | 0.974 | 0.975 | median | 296 |
| <a id="chain-rate-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 296 |
| <a id="chain-wire-block-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 19.5 kB | 19.5 kB | 19.6 kB | median | 296 |
| <a id="finality-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 152 ms | 152 ms | 152 ms | median | 296 |
| <a id="finality-p99-t3-n4-f1-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 154 ms | 154 ms | 154 ms | median | 296 |

<a id="t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 3, n = 4, f = 1, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.62 | 9.62 | 9.62 | median | 290 |
| <a id="chain-bytes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 1.21 | 1.21 | 1.21 | median | 290 |
| <a id="chain-bytes-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 93.2 kB | 93.2 kB | 93.2 kB | median | 290 |
| <a id="chain-bytes-block-blocks-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 74.9 kB | 74.9 kB | 74.9 kB | median | 290 |
| <a id="chain-bytes-block-certificates-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 527 B | 526 B | 527 B | median | 290 |
| <a id="chain-bytes-block-votes-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 17.7 kB | 17.7 kB | 17.7 kB | median | 290 |
| <a id="chain-cpu-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.398 | 0.397 | 0.399 | median | 290 |
| <a id="chain-cpu-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.07 ms | 2.07 ms | 2.07 ms | median | 290 |
| <a id="chain-latency-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.98 | 0.98 | 0.981 | median | 290 |
| <a id="chain-rate-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 290 |
| <a id="chain-wire-block-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 93.7 kB | 93.7 kB | 93.7 kB | median | 290 |
| <a id="finality-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 155 ms | 155 ms | 155 ms | median | 290 |
| <a id="finality-p99-t3-n4-f1-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 290 |

<a id="t3-n4-f1-case-f-false-rows"></a>

## t = 3, n = 4, f = 1, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t3-n4-f1-case-f-false-rows"></a>cpu-form-finalization | 126 µs | 125 µs | 129 µs | median | 32 |
| <a id="cpu-form-notarization-t3-n4-f1-case-f-false-rows"></a>cpu-form-notarization | 24.4 µs | 23.9 µs | 24.6 µs | median | 32 |
| <a id="tests-t3-n4-f1-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t3-n4-f1-case-f-false-shares"></a>

## t = 3, n = 4, f = 1, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t3-n4-f1-case-f-false-shares"></a>cpu-form-finalization | 346 µs | 326 µs | 375 µs | median | 32 |
| <a id="decodings-t3-n4-f1-case-f-false-shares"></a>decodings | 5.72 | 4 | 7 | mean | 32 |

<a id="t3-n4-f1-views1024-parcels-direct-delay-ms20-mbit100"></a>

## t = 3, n = 4, f = 1, views = 1024, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t3-n4-f1-views1024-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 1.02 s | 1.02 s | 1.02 s | median | 1 |

<a id="t3-n4-f1-views1024-parcels-direct"></a>

## t = 3, n = 4, f = 1, views = 1024, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-views1024-parcels-direct"></a>bytes-offline | 4.38 kB | 4.38 kB | 4.38 kB | mean | 1024 |
| <a id="coordinator-bytes-offline-t3-n4-f1-views1024-parcels-direct"></a>coordinator-bytes-offline | 2.42 kB | 2.42 kB | 2.42 kB | mean | 1024 |

<a id="t3-n4-f1-views1024"></a>

## t = 3, n = 4, f = 1, views = 1024

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-views1024"></a>bytes-offline | 4.35 kB | 4.35 kB | 4.35 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t3-n4-f1-views1024"></a>coordinator-bytes-offline | 14.6 kB | 14.6 kB | 14.6 kB | mean | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-views1024"></a>cpu-coordinator-offline | 1.43 ms | 1.43 ms | 1.43 ms | median | 1024 |
| <a id="cpu-party-offline-t3-n4-f1-views1024"></a>cpu-party-offline | 874 µs | 874 µs | 874 µs | median | 1024 |
| <a id="in-bytes-offline-t3-n4-f1-views1024"></a>in-bytes-offline | 3.89 kB | 3.89 kB | 3.89 kB | mean | 1 |
| <a id="store-t3-n4-f1-views1024"></a>store | 3.51 kB | 3.51 kB | 3.51 kB | mean | 1 |

<a id="t3-n4-f1"></a>

## t = 3, n = 4, f = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t3-n4-f1"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t3-n4-f1"></a>cert-bytes-notarization | 10 kB | 10 kB | 10 kB | mean | 1 |
| <a id="cpu-form-finalization-t3-n4-f1"></a>cpu-form-finalization | 103 µs | 103 µs | 104 µs | median | 256 |
| <a id="cpu-form-notarization-t3-n4-f1"></a>cpu-form-notarization | 4.59 µs | 4.29 µs | 4.7 µs | median | 256 |
| <a id="cpu-read-notarization-t3-n4-f1"></a>cpu-read-notarization | 4.83 µs | 4.72 µs | 4.95 µs | median | 256 |
| <a id="cpu-vote-finalize-t3-n4-f1"></a>cpu-vote-finalize | 34.3 µs | 34.1 µs | 34.6 µs | median | 1024 |
| <a id="cpu-vote-notarize-t3-n4-f1"></a>cpu-vote-notarize | 9.17 µs | 9.09 µs | 9.28 µs | median | 1024 |
| <a id="hints-t3-n4-f1"></a>hints | 28 | 13 | 40 | mean | 256 |
| <a id="store-view-t3-n4-f1"></a>store-view | 3.5 kB | 3.5 kB | 3.5 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n4-f1"></a>verify-bytes-first | 12 kB | 12 kB | 12 kB | mean | 1 |
| <a id="verify-time-known-t3-n4-f1"></a>verify-time-known | 28.2 µs | 28.2 µs | 28.3 µs | median | 7936 |
| <a id="vote-bytes-finalize-t3-n4-f1"></a>vote-bytes-finalize | 2.34 kB | 2.34 kB | 2.34 kB | mean | 1 |
| <a id="vote-bytes-notarize-t3-n4-f1"></a>vote-bytes-notarize | 3.45 kB | 3.45 kB | 3.45 kB | mean | 1 |

<a id="t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.76 | 9.76 | 9.76 | median | 294 |
| <a id="chain-bytes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 8.88 | 8.87 | 8.88 | median | 294 |
| <a id="chain-bytes-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 51.1 kB | 51.1 kB | 51.1 kB | median | 294 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.02 kB | 1.02 kB | 1.02 kB | median | 294 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 1.59 kB | 1.58 kB | 1.59 kB | median | 294 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 48.5 kB | 48.5 kB | 48.5 kB | median | 294 |
| <a id="chain-cpu-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.349 | 0.346 | 0.35 | median | 294 |
| <a id="chain-cpu-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.4 ms | 2.38 ms | 2.41 ms | median | 294 |
| <a id="chain-latency-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.959 | 0.959 | 0.959 | median | 294 |
| <a id="chain-rate-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 294 |
| <a id="chain-wire-block-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 52.6 kB | 52.6 kB | 52.6 kB | median | 294 |
| <a id="finality-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 153 ms | 153 ms | 153 ms | median | 294 |
| <a id="finality-p99-t7-n10-f3-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 155 ms | 155 ms | 155 ms | median | 294 |

<a id="t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 7, n = 10, f = 3, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.11 | 9.11 | 9.11 | median | 275 |
| <a id="chain-bytes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 1.47 | 1.47 | 1.47 | median | 275 |
| <a id="chain-bytes-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 140 kB | 140 kB | 140 kB | median | 275 |
| <a id="chain-bytes-block-blocks-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 90.1 kB | 90 kB | 90.1 kB | median | 275 |
| <a id="chain-bytes-block-certificates-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 1.59 kB | 1.59 kB | 1.59 kB | median | 275 |
| <a id="chain-bytes-block-votes-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 48.5 kB | 48.5 kB | 48.5 kB | median | 275 |
| <a id="chain-cpu-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.396 | 0.394 | 0.4 | median | 275 |
| <a id="chain-cpu-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 2.89 ms | 2.89 ms | 2.93 ms | median | 275 |
| <a id="chain-latency-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.973 | 0.973 | 0.973 | median | 275 |
| <a id="chain-rate-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 275 |
| <a id="chain-wire-block-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 142 kB | 142 kB | 142 kB | median | 275 |
| <a id="finality-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 161 ms | 161 ms | 161 ms | median | 275 |
| <a id="finality-p99-t7-n10-f3-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 275 |

<a id="t7-n10-f3-case-f-false-rows"></a>

## t = 7, n = 10, f = 3, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t7-n10-f3-case-f-false-rows"></a>cpu-form-finalization | 227 µs | 226 µs | 230 µs | median | 32 |
| <a id="cpu-form-notarization-t7-n10-f3-case-f-false-rows"></a>cpu-form-notarization | 109 µs | 108 µs | 109 µs | median | 32 |
| <a id="tests-t7-n10-f3-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t7-n10-f3-case-f-false-shares"></a>

## t = 7, n = 10, f = 3, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t7-n10-f3-case-f-false-shares"></a>cpu-form-finalization | 700 µs | 693 µs | 708 µs | median | 32 |
| <a id="decodings-t7-n10-f3-case-f-false-shares"></a>decodings | 16.5 | 8 | 26 | mean | 32 |

<a id="t7-n10-f3-views1024-parcels-direct-delay-ms20-mbit100"></a>

## t = 7, n = 10, f = 3, views = 1024, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t7-n10-f3-views1024-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 1.64 s | 1.64 s | 1.64 s | median | 1 |

<a id="t7-n10-f3-views1024-parcels-direct"></a>

## t = 7, n = 10, f = 3, views = 1024, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-views1024-parcels-direct"></a>bytes-offline | 6.54 kB | 6.54 kB | 6.54 kB | mean | 1024 |
| <a id="coordinator-bytes-offline-t7-n10-f3-views1024-parcels-direct"></a>coordinator-bytes-offline | 7.68 kB | 7.68 kB | 7.68 kB | mean | 1024 |

<a id="t7-n10-f3-views1024"></a>

## t = 7, n = 10, f = 3, views = 1024

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-views1024"></a>bytes-offline | 6.45 kB | 6.45 kB | 6.45 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t7-n10-f3-views1024"></a>coordinator-bytes-offline | 60.7 kB | 60.7 kB | 60.7 kB | mean | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-views1024"></a>cpu-coordinator-offline | 1.99 ms | 1.99 ms | 1.99 ms | median | 1024 |
| <a id="cpu-party-offline-t7-n10-f3-views1024"></a>cpu-party-offline | 818 µs | 818 µs | 818 µs | median | 1024 |
| <a id="in-bytes-offline-t7-n10-f3-views1024"></a>in-bytes-offline | 6.72 kB | 6.72 kB | 6.72 kB | mean | 1 |
| <a id="store-t7-n10-f3-views1024"></a>store | 3.39 kB | 3.39 kB | 3.39 kB | mean | 1 |

<a id="t7-n10-f3"></a>

## t = 7, n = 10, f = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t7-n10-f3"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t7-n10-f3"></a>cert-bytes-notarization | 23.3 kB | 23.3 kB | 23.3 kB | mean | 1 |
| <a id="cpu-form-finalization-t7-n10-f3"></a>cpu-form-finalization | 124 µs | 123 µs | 125 µs | median | 256 |
| <a id="cpu-form-notarization-t7-n10-f3"></a>cpu-form-notarization | 9.61 µs | 9.43 µs | 9.93 µs | median | 256 |
| <a id="cpu-read-notarization-t7-n10-f3"></a>cpu-read-notarization | 8.87 µs | 8.76 µs | 9.24 µs | median | 256 |
| <a id="cpu-vote-finalize-t7-n10-f3"></a>cpu-vote-finalize | 34.2 µs | 34 µs | 35.3 µs | median | 2560 |
| <a id="cpu-vote-notarize-t7-n10-f3"></a>cpu-vote-notarize | 15.6 µs | 15.6 µs | 15.9 µs | median | 2560 |
| <a id="hints-t7-n10-f3"></a>hints | 28.3 | 15 | 42 | mean | 256 |
| <a id="store-view-t7-n10-f3"></a>store-view | 3.39 kB | 3.39 kB | 3.39 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f3"></a>verify-bytes-first | 18.6 kB | 18.6 kB | 18.6 kB | mean | 1 |
| <a id="verify-time-known-t7-n10-f3"></a>verify-time-known | 28.2 µs | 28.2 µs | 28.2 µs | median | 7936 |
| <a id="vote-bytes-finalize-t7-n10-f3"></a>vote-bytes-finalize | 1.72 kB | 1.72 kB | 1.72 kB | mean | 1 |
| <a id="vote-bytes-notarize-t7-n10-f3"></a>vote-bytes-notarize | 3.56 kB | 3.56 kB | 3.56 kB | mean | 1 |

<a id="t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.66 | 9.66 | 9.66 | median | 288 |
| <a id="chain-bytes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 9.44 | 9.43 | 9.44 | median | 288 |
| <a id="chain-bytes-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 130 kB | 130 kB | 130 kB | median | 288 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.1 kB | 1.1 kB | 1.1 kB | median | 288 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 4.28 kB | 4.28 kB | 4.28 kB | median | 288 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 125 kB | 125 kB | 125 kB | median | 288 |
| <a id="chain-cpu-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.355 | 0.354 | 0.363 | median | 288 |
| <a id="chain-cpu-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 4.41 ms | 4.36 ms | 4.5 ms | median | 288 |
| <a id="chain-latency-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.923 | 0.923 | 0.923 | median | 288 |
| <a id="chain-rate-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.08 | 1.08 | 1.08 | median | 288 |
| <a id="chain-wire-block-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 134 kB | 134 kB | 134 kB | median | 288 |
| <a id="finality-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 154 ms | 154 ms | 154 ms | median | 288 |
| <a id="finality-p99-t17-n25-f8-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 156 ms | 156 ms | 156 ms | median | 288 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, liars = on, warm-ms = 4000, group = locked

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>block-rate | 8 | 8 | 8.01 | median | 240 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes | 2.07 | 2.07 | 2.07 | median | 240 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block | 225 kB | 225 kB | 226 kB | median | 240 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.7 kB | median | 240 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 4.27 kB | 4.27 kB | 4.28 kB | median | 240 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 125 kB | 125 kB | 125 kB | median | 240 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-cpu | 0.518 | 0.513 | 0.52 | median | 240 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-cpu-block | 6.59 ms | 6.48 ms | 6.6 ms | median | 240 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-latency | 0.969 | 0.969 | 0.969 | median | 240 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 240 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-wire-block | 229 kB | 229 kB | 230 kB | median | 240 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>finality | 177 ms | 177 ms | 177 ms | median | 240 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>finality-p99 | 179 ms | 179 ms | 180 ms | median | 240 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 8.11 | 8.11 | 8.11 | median | 244 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 2.07 | 2.07 | 2.07 | median | 244 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 225 kB | 225 kB | 226 kB | median | 244 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 96 kB | 96 kB | 96.1 kB | median | 244 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 4.27 kB | 4.27 kB | 4.28 kB | median | 244 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 125 kB | 125 kB | 125 kB | median | 244 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.381 | 0.381 | 0.385 | median | 244 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 4.86 ms | 4.83 ms | 4.91 ms | median | 244 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.955 | 0.955 | 0.955 | median | 244 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 244 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 229 kB | 229 kB | 230 kB | median | 244 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 174 ms | 174 ms | 174 ms | median | 244 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 175 ms | 175 ms | 175 ms | median | 244 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.15 | 6.15 | 6.17 | median | 370 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 1.83 | 1.83 | 1.85 | median | 370 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 254 kB | 254 kB | 254 kB | median | 370 |
| <a id="chain-bytes-block-backfill-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 36.7 kB | 36.4 kB | 37.6 kB | median | 370 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.6 kB | 96.2 kB | 96.6 kB | median | 370 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 13.7 kB | 13.6 kB | 13.7 kB | median | 370 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 107 kB | 106 kB | 107 kB | median | 370 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.409 | 0.404 | 0.412 | median | 370 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 4.56 ms | 4.55 ms | 4.59 ms | median | 370 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.956 | 0.956 | 0.956 | median | 370 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 0.911 | 0.898 | 0.929 | median | 370 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 257 kB | 257 kB | 258 kB | median | 370 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 370 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 175 ms | 175 ms | 175 ms | median | 370 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 517 ms | 515 ms | 539 ms | median | 370 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 297 ms | 297 ms | 297 ms | median | 370 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 7.1 | 7.1 | 7.1 | median | 426 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 1.96 | 1.96 | 1.96 | median | 426 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 204 kB | 204 kB | 204 kB | median | 426 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 93.6 kB | 93.6 kB | 93.6 kB | median | 426 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 3.2 kB | 3.2 kB | 3.2 kB | median | 426 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 107 kB | 107 kB | 107 kB | median | 426 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.342 | 0.341 | 0.344 | median | 426 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 5.04 ms | 5.02 ms | 5.05 ms | median | 426 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.955 | 0.955 | 0.955 | median | 426 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.04 | 1.04 | median | 426 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 207 kB | 207 kB | 207 kB | median | 426 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 64 | 64 | 64 | median | 426 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 169 ms | 169 ms | 169 ms | median | 426 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 171 ms | 171 ms | 171 ms | median | 426 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 540 ms | 540 ms | 541 ms | median | 426 |

<a id="t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 17, n = 25, f = 8, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 7.05 | 7.05 | 7.05 | median | 423 |
| <a id="chain-bytes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 1.96 | 1.96 | 1.97 | median | 423 |
| <a id="chain-bytes-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 205 kB | 205 kB | 205 kB | median | 423 |
| <a id="chain-bytes-block-blocks-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 94.3 kB | 94.3 kB | 94.3 kB | median | 423 |
| <a id="chain-bytes-block-certificates-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 3.22 kB | 3.22 kB | 3.22 kB | median | 423 |
| <a id="chain-bytes-block-votes-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 108 kB | 108 kB | 108 kB | median | 423 |
| <a id="chain-cpu-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.338 | 0.336 | 0.339 | median | 423 |
| <a id="chain-cpu-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 5.06 ms | 5.05 ms | 5.07 ms | median | 423 |
| <a id="chain-latency-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.955 | 0.955 | 0.955 | median | 423 |
| <a id="chain-rate-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.05 | 1.05 | 1.06 | median | 423 |
| <a id="chain-wire-block-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 208 kB | 208 kB | 209 kB | median | 423 |
| <a id="empty-views-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 67 | 67 | 67 | median | 423 |
| <a id="finality-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 169 ms | 169 ms | 169 ms | median | 423 |
| <a id="finality-p99-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 171 ms | 171 ms | 171 ms | median | 423 |
| <a id="longest-gap-t17-n25-f8-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 173 ms | 172 ms | 173 ms | median | 423 |

<a id="t17-n25-f8-case-f-false-rows"></a>

## t = 17, n = 25, f = 8, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t17-n25-f8-case-f-false-rows"></a>cpu-form-finalization | 770 µs | 766 µs | 778 µs | median | 32 |
| <a id="cpu-form-notarization-t17-n25-f8-case-f-false-rows"></a>cpu-form-notarization | 635 µs | 631 µs | 639 µs | median | 32 |
| <a id="tests-t17-n25-f8-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t17-n25-f8-case-f-false-shares"></a>

## t = 17, n = 25, f = 8, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t17-n25-f8-case-f-false-shares"></a>cpu-form-finalization | 2.45 ms | 2.22 ms | 2.94 ms | median | 32 |
| <a id="decodings-t17-n25-f8-case-f-false-shares"></a>decodings | 264 | 31 | 1,089 | mean | 32 |

<a id="t17-n25-f8-views1024-parcels-direct-delay-ms20-mbit100"></a>

## t = 17, n = 25, f = 8, views = 1024, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t17-n25-f8-views1024-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 3.16 s | 3.16 s | 3.16 s | median | 1 |

<a id="t17-n25-f8-views1024-parcels-direct"></a>

## t = 17, n = 25, f = 8, views = 1024, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-views1024-parcels-direct"></a>bytes-offline | 9.38 kB | 9.38 kB | 9.38 kB | mean | 1024 |
| <a id="coordinator-bytes-offline-t17-n25-f8-views1024-parcels-direct"></a>coordinator-bytes-offline | 23.8 kB | 23.8 kB | 23.8 kB | mean | 1024 |

<a id="t17-n25-f8-views1024"></a>

## t = 17, n = 25, f = 8, views = 1024

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-views1024"></a>bytes-offline | 9.1 kB | 9.1 kB | 9.1 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t17-n25-f8-views1024"></a>coordinator-bytes-offline | 226 kB | 226 kB | 226 kB | mean | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-views1024"></a>cpu-coordinator-offline | 3.46 ms | 3.46 ms | 3.46 ms | median | 1024 |
| <a id="cpu-party-offline-t17-n25-f8-views1024"></a>cpu-party-offline | 904 µs | 904 µs | 904 µs | median | 1024 |
| <a id="in-bytes-offline-t17-n25-f8-views1024"></a>in-bytes-offline | 10.7 kB | 10.7 kB | 10.7 kB | mean | 1 |
| <a id="store-t17-n25-f8-views1024"></a>store | 4.22 kB | 4.22 kB | 4.22 kB | mean | 1 |

<a id="t17-n25-f8"></a>

## t = 17, n = 25, f = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t17-n25-f8"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t17-n25-f8"></a>cert-bytes-notarization | 56.6 kB | 56.6 kB | 56.6 kB | mean | 1 |
| <a id="cpu-form-finalization-t17-n25-f8"></a>cpu-form-finalization | 159 µs | 158 µs | 161 µs | median | 256 |
| <a id="cpu-form-notarization-t17-n25-f8"></a>cpu-form-notarization | 26 µs | 25.1 µs | 26.8 µs | median | 256 |
| <a id="cpu-read-notarization-t17-n25-f8"></a>cpu-read-notarization | 19.7 µs | 19.4 µs | 20.1 µs | median | 256 |
| <a id="cpu-vote-finalize-t17-n25-f8"></a>cpu-vote-finalize | 41.9 µs | 40.9 µs | 42.1 µs | median | 6400 |
| <a id="cpu-vote-notarize-t17-n25-f8"></a>cpu-vote-notarize | 33.4 µs | 32.8 µs | 33.5 µs | median | 6400 |
| <a id="hints-t17-n25-f8"></a>hints | 29.1 | 18 | 45 | mean | 256 |
| <a id="store-view-t17-n25-f8"></a>store-view | 4.21 kB | 4.21 kB | 4.21 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f8"></a>verify-bytes-first | 35.2 kB | 35.2 kB | 35.2 kB | mean | 1 |
| <a id="verify-time-known-t17-n25-f8"></a>verify-time-known | 28.2 µs | 28.2 µs | 28.2 µs | median | 7936 |
| <a id="vote-bytes-finalize-t17-n25-f8"></a>vote-bytes-finalize | 1.26 kB | 1.26 kB | 1.26 kB | mean | 1 |
| <a id="vote-bytes-notarize-t17-n25-f8"></a>vote-bytes-notarize | 3.84 kB | 3.84 kB | 3.84 kB | mean | 1 |

<a id="t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.58 | 9.58 | 9.58 | median | 287 |
| <a id="chain-bytes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 10.5 | 10.5 | 10.5 | median | 287 |
| <a id="chain-bytes-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 212 kB | 211 kB | 212 kB | median | 287 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.11 kB | 1.11 kB | 1.11 kB | median | 287 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.47 kB | 6.45 kB | 6.47 kB | median | 287 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 204 kB | 204 kB | 204 kB | median | 287 |
| <a id="chain-cpu-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.386 | 0.383 | 0.391 | median | 287 |
| <a id="chain-cpu-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 6.34 ms | 6.26 ms | 6.43 ms | median | 287 |
| <a id="chain-latency-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.902 | 0.902 | 0.902 | median | 287 |
| <a id="chain-rate-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.1 | 1.1 | 1.1 | median | 287 |
| <a id="chain-wire-block-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 218 kB | 217 kB | 218 kB | median | 287 |
| <a id="finality-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 155 ms | 155 ms | 155 ms | median | 287 |
| <a id="finality-p99-t25-n37-f12-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 157 ms | 157 ms | 157 ms | median | 287 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, liars = on, warm-ms = 4000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>block-rate | 7.32 | 7.32 | 7.32 | median | 221 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes | 2.64 | 2.64 | 2.64 | median | 221 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block | 307 kB | 307 kB | 307 kB | median | 221 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 97.1 kB | 97.1 kB | 97.2 kB | median | 221 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.46 kB | 6.45 kB | 6.47 kB | median | 221 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 203 kB | 203 kB | 203 kB | median | 221 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-cpu | 0.636 | 0.635 | 0.642 | median | 221 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-cpu-block | 10.8 ms | 10.8 ms | 10.9 ms | median | 221 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-latency | 0.965 | 0.965 | 0.966 | median | 221 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 221 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>chain-wire-block | 313 kB | 313 kB | 313 kB | median | 221 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>finality | 189 ms | 189 ms | 189 ms | median | 221 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-liars-on-warm-ms4000-group-locked"></a>finality-p99 | 191 ms | 191 ms | 191 ms | median | 221 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 7.44 | 7.44 | 7.44 | median | 222 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 2.65 | 2.65 | 2.65 | median | 222 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 308 kB | 308 kB | 308 kB | median | 222 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 98.2 kB | 98.2 kB | 98.2 kB | median | 222 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 6.45 kB | 6.45 kB | 6.45 kB | median | 222 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 203 kB | 203 kB | 203 kB | median | 222 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.421 | 0.418 | 0.425 | median | 222 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 7.14 ms | 7.09 ms | 7.21 ms | median | 222 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.945 | 0.945 | 0.946 | median | 222 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.03 | 1.03 | 1.03 | median | 222 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 314 kB | 314 kB | 314 kB | median | 222 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 185 ms | 185 ms | 186 ms | median | 222 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 187 ms | 186 ms | 187 ms | median | 222 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = one-holder, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 5.85 | 5.85 | 5.88 | median | 352 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.39 | 2.3 | 2.41 | median | 352 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 333 kB | 332 kB | 334 kB | median | 352 |
| <a id="chain-bytes-block-backfill-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-backfill | 40 kB | 39.4 kB | 40.7 kB | median | 352 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 99.8 kB | 99.8 kB | 100 kB | median | 352 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 19.8 kB | 19.8 kB | 19.8 kB | median | 352 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 174 kB | 173 kB | 174 kB | median | 352 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.471 | 0.453 | 0.474 | median | 352 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 6.65 ms | 6.65 ms | 6.68 ms | median | 352 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.946 | 0.863 | 0.946 | median | 352 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 0.951 | 0.948 | 0.955 | median | 352 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 339 kB | 338 kB | 340 kB | median | 352 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 0 | 0 | 0 | median | 352 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 186 ms | 186 ms | 186 ms | median | 352 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 579 ms | 555 ms | 580 ms | median | 352 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-one-holder-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 313 ms | 313 ms | 313 ms | median | 352 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-row, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.7 | 6.7 | 6.7 | median | 402 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.44 | 2.44 | 2.46 | median | 402 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 274 kB | 273 kB | 274 kB | median | 402 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.9 kB | 96.5 kB | 96.9 kB | median | 402 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 4.86 kB | 4.85 kB | 4.86 kB | median | 402 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 172 kB | 172 kB | 172 kB | median | 402 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.378 | 0.361 | 0.381 | median | 402 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 7.26 ms | 7.23 ms | 7.34 ms | median | 402 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.944 | 0.944 | 0.944 | median | 402 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.03 | 1.08 | median | 402 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 278 kB | 278 kB | 278 kB | median | 402 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 60 | 60 | 60 | median | 402 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 177 ms | 177 ms | 177 ms | median | 402 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 179 ms | 179 ms | 179 ms | median | 402 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-row-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 762 ms | 762 ms | 763 ms | median | 402 |

<a id="t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>

## t = 25, n = 37, f = 12, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = silent-spread, clock = timed, library = plain, warm-ms = 8000, span-ms = 20000, group = locked

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>block-rate | 6.65 | 6.65 | 6.65 | median | 399 |
| <a id="chain-bytes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes | 2.47 | 2.47 | 2.49 | median | 399 |
| <a id="chain-bytes-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block | 274 kB | 274 kB | 274 kB | median | 399 |
| <a id="chain-bytes-block-blocks-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 96.1 kB | 96.1 kB | 96.1 kB | median | 399 |
| <a id="chain-bytes-block-certificates-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 4.87 kB | 4.87 kB | 4.87 kB | median | 399 |
| <a id="chain-bytes-block-votes-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-bytes-block-votes | 173 kB | 173 kB | 173 kB | median | 399 |
| <a id="chain-cpu-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu | 0.379 | 0.373 | 0.387 | median | 399 |
| <a id="chain-cpu-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-cpu-block | 7.31 ms | 7.31 ms | 7.43 ms | median | 399 |
| <a id="chain-latency-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-latency | 0.944 | 0.944 | 0.945 | median | 399 |
| <a id="chain-rate-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-rate | 1.03 | 1 | 1.07 | median | 399 |
| <a id="chain-wire-block-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>chain-wire-block | 279 kB | 279 kB | 279 kB | median | 399 |
| <a id="empty-views-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>empty-views | 64 | 64 | 64 | median | 399 |
| <a id="finality-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality | 177 ms | 177 ms | 177 ms | median | 399 |
| <a id="finality-p99-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>finality-p99 | 179 ms | 179 ms | 180 ms | median | 399 |
| <a id="longest-gap-t25-n37-f12-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-silent-spread-clock-timed-library-plain-warm-ms8000-span-ms20000-group-locked"></a>longest-gap | 181 ms | 180 ms | 181 ms | median | 399 |

<a id="t25-n37-f12-case-f-false-rows"></a>

## t = 25, n = 37, f = 12, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t25-n37-f12-case-f-false-rows"></a>cpu-form-finalization | 1.6 ms | 1.58 ms | 1.61 ms | median | 32 |
| <a id="cpu-form-notarization-t25-n37-f12-case-f-false-rows"></a>cpu-form-notarization | 1.43 ms | 1.42 ms | 1.45 ms | median | 32 |
| <a id="tests-t25-n37-f12-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t25-n37-f12-case-f-false-shares"></a>

## t = 25, n = 37, f = 12, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t25-n37-f12-case-f-false-shares"></a>cpu-form-finalization | 4.47 ms | 3.87 ms | 6.26 ms | median | 32 |
| <a id="decodings-t25-n37-f12-case-f-false-shares"></a>decodings | 217 | 29 | 859 | mean | 32 |

<a id="t25-n37-f12-views1024-parcels-direct-delay-ms20-mbit100"></a>

## t = 25, n = 37, f = 12, views = 1024, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t25-n37-f12-views1024-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 4.88 s | 4.88 s | 4.88 s | median | 1 |

<a id="t25-n37-f12-views1024-parcels-direct"></a>

## t = 25, n = 37, f = 12, views = 1024, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-views1024-parcels-direct"></a>bytes-offline | 13.5 kB | 13.5 kB | 13.5 kB | mean | 1024 |
| <a id="coordinator-bytes-offline-t25-n37-f12-views1024-parcels-direct"></a>coordinator-bytes-offline | 40.4 kB | 40.4 kB | 40.4 kB | mean | 1024 |

<a id="t25-n37-f12-views1024"></a>

## t = 25, n = 37, f = 12, views = 1024

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-views1024"></a>bytes-offline | 13 kB | 13 kB | 13 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t25-n37-f12-views1024"></a>coordinator-bytes-offline | 485 kB | 485 kB | 485 kB | mean | 1 |
| <a id="cpu-coordinator-offline-t25-n37-f12-views1024"></a>cpu-coordinator-offline | 4.92 ms | 4.92 ms | 4.92 ms | median | 1024 |
| <a id="cpu-party-offline-t25-n37-f12-views1024"></a>cpu-party-offline | 1.07 ms | 1.07 ms | 1.07 ms | median | 1024 |
| <a id="in-bytes-offline-t25-n37-f12-views1024"></a>in-bytes-offline | 15.6 kB | 15.6 kB | 15.6 kB | mean | 1 |
| <a id="store-t25-n37-f12-views1024"></a>store | 5.46 kB | 5.46 kB | 5.46 kB | mean | 1 |

<a id="t25-n37-f12"></a>

## t = 25, n = 37, f = 12

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t25-n37-f12"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t25-n37-f12"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t25-n37-f12"></a>cert-bytes-notarization | 83.1 kB | 83.1 kB | 83.1 kB | mean | 1 |
| <a id="cpu-form-finalization-t25-n37-f12"></a>cpu-form-finalization | 205 µs | 201 µs | 211 µs | median | 256 |
| <a id="cpu-form-notarization-t25-n37-f12"></a>cpu-form-notarization | 43 µs | 41.3 µs | 43.4 µs | median | 256 |
| <a id="cpu-read-notarization-t25-n37-f12"></a>cpu-read-notarization | 29 µs | 28.5 µs | 29.5 µs | median | 256 |
| <a id="cpu-vote-finalize-t25-n37-f12"></a>cpu-vote-finalize | 52.3 µs | 50.9 µs | 52.6 µs | median | 9472 |
| <a id="cpu-vote-notarize-t25-n37-f12"></a>cpu-vote-notarize | 48 µs | 47 µs | 48.3 µs | median | 9472 |
| <a id="hints-t25-n37-f12"></a>hints | 31 | 18 | 51 | mean | 256 |
| <a id="store-view-t25-n37-f12"></a>store-view | 5.46 kB | 5.46 kB | 5.46 kB | mean | 1 |
| <a id="verify-bytes-first-t25-n37-f12"></a>verify-bytes-first | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="verify-time-known-t25-n37-f12"></a>verify-time-known | 28.3 µs | 28.2 µs | 28.3 µs | median | 7936 |
| <a id="vote-bytes-finalize-t25-n37-f12"></a>vote-bytes-finalize | 1.48 kB | 1.48 kB | 1.48 kB | mean | 1 |
| <a id="vote-bytes-notarize-t25-n37-f12"></a>vote-bytes-notarize | 4.07 kB | 4.07 kB | 4.07 kB | mean | 1 |

<a id="t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>

## t = 34, n = 50, f = 16, block = 100000, regions = 5, delay-ms = 52, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, span-ms = 20000, group = locked

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>block-rate | 5.63 | 5.63 | 5.63 | median | 339 |
| <a id="chain-bytes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes | 3.28 | 3.27 | 3.29 | median | 339 |
| <a id="chain-bytes-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block | 407 kB | 407 kB | 407 kB | median | 339 |
| <a id="chain-bytes-block-blocks-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-blocks | 97.7 kB | 97.7 kB | 97.7 kB | median | 339 |
| <a id="chain-bytes-block-certificates-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-certificates | 8.87 kB | 8.86 kB | 8.87 kB | median | 339 |
| <a id="chain-bytes-block-votes-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-bytes-block-votes | 300 kB | 300 kB | 300 kB | median | 339 |
| <a id="chain-cpu-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-cpu | 0.448 | 0.446 | 0.452 | median | 339 |
| <a id="chain-cpu-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-cpu-block | 9.48 ms | 9.47 ms | 9.53 ms | median | 339 |
| <a id="chain-latency-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-latency | 0.953 | 0.953 | 0.96 | median | 339 |
| <a id="chain-rate-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-rate | 1.04 | 1.01 | 1.04 | median | 339 |
| <a id="chain-wire-block-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>chain-wire-block | 415 kB | 415 kB | 415 kB | median | 339 |
| <a id="finality-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>finality | 252 ms | 252 ms | 252 ms | median | 339 |
| <a id="finality-p99-t34-n50-f16-block100000-regions5-delay-ms52-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-span-ms20000-group-locked"></a>finality-p99 | 304 ms | 304 ms | 304 ms | median | 339 |

<a id="t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 9.13 | 9.13 | 9.13 | median | 273 |
| <a id="chain-bytes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 12.5 | 12.5 | 12.5 | median | 273 |
| <a id="chain-bytes-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 431 kB | 431 kB | 431 kB | median | 273 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.12 kB | 1.12 kB | 1.12 kB | median | 273 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 11.4 kB | 11.4 kB | 11.4 kB | median | 273 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 419 kB | 419 kB | 419 kB | median | 273 |
| <a id="chain-cpu-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.453 | 0.446 | 0.455 | median | 273 |
| <a id="chain-cpu-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 11.4 ms | 11.1 ms | 11.4 ms | median | 273 |
| <a id="chain-latency-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.882 | 0.882 | 0.882 | median | 273 |
| <a id="chain-rate-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.11 | 1.11 | 1.11 | median | 273 |
| <a id="chain-wire-block-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 441 kB | 441 kB | 441 kB | median | 273 |
| <a id="finality-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 161 ms | 161 ms | 161 ms | median | 273 |
| <a id="finality-p99-t43-n64-f21-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 162 ms | 162 ms | 162 ms | median | 273 |

<a id="t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 43, n = 64, f = 21, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 6.21 | 6.2 | 6.21 | median | 186 |
| <a id="chain-bytes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 4.05 | 4.04 | 4.05 | median | 186 |
| <a id="chain-bytes-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 529 kB | 529 kB | 530 kB | median | 186 |
| <a id="chain-bytes-block-blocks-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 98.4 kB | 98.4 kB | 98.5 kB | median | 186 |
| <a id="chain-bytes-block-certificates-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 11.4 kB | 11.4 kB | 11.5 kB | median | 186 |
| <a id="chain-bytes-block-votes-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 420 kB | 420 kB | 420 kB | median | 186 |
| <a id="chain-cpu-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.478 | 0.476 | 0.496 | median | 186 |
| <a id="chain-cpu-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 12.4 ms | 12.3 ms | 12.9 ms | median | 186 |
| <a id="chain-latency-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.942 | 0.942 | 0.943 | median | 186 |
| <a id="chain-rate-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.02 | 1.02 | 1.02 | median | 186 |
| <a id="chain-wire-block-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 539 kB | 539 kB | 540 kB | median | 186 |
| <a id="finality-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 213 ms | 213 ms | 213 ms | median | 186 |
| <a id="finality-p99-t43-n64-f21-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 214 ms | 214 ms | 214 ms | median | 186 |

<a id="t43-n64-f21-case-f-false-rows"></a>

## t = 43, n = 64, f = 21, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t43-n64-f21-case-f-false-rows"></a>cpu-form-finalization | 5.06 ms | 4.9 ms | 5.2 ms | median | 32 |
| <a id="cpu-form-notarization-t43-n64-f21-case-f-false-rows"></a>cpu-form-notarization | 4.9 ms | 4.75 ms | 5.06 ms | median | 32 |
| <a id="tests-t43-n64-f21-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t43-n64-f21-case-f-false-shares"></a>

## t = 43, n = 64, f = 21, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t43-n64-f21-case-f-false-shares"></a>cpu-form-finalization | 11.6 ms | 10.1 ms | 14.4 ms | median | 32 |
| <a id="decodings-t43-n64-f21-case-f-false-shares"></a>decodings | 200 | 46 | 845 | mean | 32 |

<a id="t43-n64-f21-views512-parcels-direct-delay-ms20-mbit100"></a>

## t = 43, n = 64, f = 21, views = 512, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t43-n64-f21-views512-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 7.25 s | 7.25 s | 7.25 s | median | 1 |

<a id="t43-n64-f21-views512-parcels-direct"></a>

## t = 43, n = 64, f = 21, views = 512, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t43-n64-f21-views512-parcels-direct"></a>bytes-offline | 26.4 kB | 26.4 kB | 26.4 kB | mean | 512 |
| <a id="coordinator-bytes-offline-t43-n64-f21-views512-parcels-direct"></a>coordinator-bytes-offline | 138 kB | 138 kB | 138 kB | mean | 512 |

<a id="t43-n64-f21-views512"></a>

## t = 43, n = 64, f = 21, views = 512

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t43-n64-f21-views512"></a>bytes-offline | 24.3 kB | 24.3 kB | 24.3 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t43-n64-f21-views512"></a>coordinator-bytes-offline | 1.68 MB | 1.68 MB | 1.68 MB | mean | 1 |
| <a id="cpu-coordinator-offline-t43-n64-f21-views512"></a>cpu-coordinator-offline | 13.8 ms | 13.8 ms | 13.8 ms | median | 512 |
| <a id="cpu-party-offline-t43-n64-f21-views512"></a>cpu-party-offline | 1.67 ms | 1.67 ms | 1.67 ms | median | 512 |
| <a id="in-bytes-offline-t43-n64-f21-views512"></a>in-bytes-offline | 30.7 kB | 30.7 kB | 30.7 kB | mean | 1 |
| <a id="store-t43-n64-f21-views512"></a>store | 8.28 kB | 8.28 kB | 8.28 kB | mean | 1 |

<a id="t43-n64-f21"></a>

## t = 43, n = 64, f = 21

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t43-n64-f21"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t43-n64-f21"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t43-n64-f21"></a>cert-bytes-notarization | 143 kB | 143 kB | 143 kB | mean | 1 |
| <a id="cpu-form-finalization-t43-n64-f21"></a>cpu-form-finalization | 325 µs | 320 µs | 335 µs | median | 256 |
| <a id="cpu-form-notarization-t43-n64-f21"></a>cpu-form-notarization | 92.1 µs | 90.9 µs | 94.2 µs | median | 256 |
| <a id="cpu-read-notarization-t43-n64-f21"></a>cpu-read-notarization | 54.4 µs | 53.7 µs | 55.1 µs | median | 256 |
| <a id="cpu-vote-finalize-t43-n64-f21"></a>cpu-vote-finalize | 76.8 µs | 76.5 µs | 77.1 µs | median | 16384 |
| <a id="cpu-vote-notarize-t43-n64-f21"></a>cpu-vote-notarize | 83.8 µs | 83.5 µs | 84.9 µs | median | 16384 |
| <a id="hints-t43-n64-f21"></a>hints | 31.3 | 17 | 43 | mean | 256 |
| <a id="store-view-t43-n64-f21"></a>store-view | 8.27 kB | 8.27 kB | 8.27 kB | mean | 1 |
| <a id="verify-bytes-first-t43-n64-f21"></a>verify-bytes-first | 78.2 kB | 78.2 kB | 78.2 kB | mean | 1 |
| <a id="verify-time-known-t43-n64-f21"></a>verify-time-known | 28.2 µs | 28.2 µs | 28.3 µs | median | 7936 |
| <a id="vote-bytes-finalize-t43-n64-f21"></a>vote-bytes-finalize | 1.99 kB | 1.99 kB | 1.99 kB | mean | 1 |
| <a id="vote-bytes-notarize-t43-n64-f21"></a>vote-bytes-notarize | 4.57 kB | 4.57 kB | 4.57 kB | mean | 1 |

<a id="t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 1000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 8.56 | 8.56 | 8.57 | median | 255 |
| <a id="chain-bytes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 15.3 | 15.2 | 15.3 | median | 255 |
| <a id="chain-bytes-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 816 kB | 814 kB | 816 kB | median | 255 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 1.14 kB | 1.14 kB | 1.14 kB | median | 255 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 18.5 kB | 18.5 kB | 18.5 kB | median | 255 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 796 kB | 794 kB | 797 kB | median | 255 |
| <a id="chain-cpu-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.515 | 0.514 | 0.516 | median | 255 |
| <a id="chain-cpu-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 18.8 ms | 18.8 ms | 18.9 ms | median | 255 |
| <a id="chain-latency-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.862 | 0.862 | 0.863 | median | 255 |
| <a id="chain-rate-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.12 | 1.12 | 1.12 | median | 255 |
| <a id="chain-wire-block-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 832 kB | 829 kB | 832 kB | median | 255 |
| <a id="finality-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 169 ms | 169 ms | 169 ms | median | 255 |
| <a id="finality-p99-t67-n100-f33-block1000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 171 ms | 171 ms | 171 ms | median | 255 |

<a id="t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>

## t = 67, n = 100, f = 33, block = 100000, regions = 1, delay-ms = 50, mbit = 1000, cores = 2, relay = on, fault = calm, clock = timed, library = plain, warm-ms = 4000, group = locked

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="block-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>block-rate | 5.07 | 5.07 | 5.07 | median | 150 |
| <a id="chain-bytes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes | 6.05 | 6.05 | 6.05 | median | 150 |
| <a id="chain-bytes-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block | 916 kB | 915 kB | 916 kB | median | 150 |
| <a id="chain-bytes-block-blocks-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-blocks | 99.7 kB | 99.6 kB | 99.7 kB | median | 150 |
| <a id="chain-bytes-block-certificates-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-certificates | 18.4 kB | 18.4 kB | 18.4 kB | median | 150 |
| <a id="chain-bytes-block-votes-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-bytes-block-votes | 797 kB | 797 kB | 798 kB | median | 150 |
| <a id="chain-cpu-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu | 0.509 | 0.508 | 0.512 | median | 150 |
| <a id="chain-cpu-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-cpu-block | 18.8 ms | 18.8 ms | 18.9 ms | median | 150 |
| <a id="chain-latency-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-latency | 0.942 | 0.942 | 0.942 | median | 150 |
| <a id="chain-rate-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-rate | 1.01 | 1.01 | 1.01 | median | 150 |
| <a id="chain-wire-block-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>chain-wire-block | 931 kB | 931 kB | 932 kB | median | 150 |
| <a id="finality-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality | 249 ms | 249 ms | 249 ms | median | 150 |
| <a id="finality-p99-t67-n100-f33-block100000-regions1-delay-ms50-mbit1000-cores2-relay-on-fault-calm-clock-timed-library-plain-warm-ms4000-group-locked"></a>finality-p99 | 251 ms | 251 ms | 251 ms | median | 150 |

<a id="t67-n100-f33-case-f-false-rows"></a>

## t = 67, n = 100, f = 33, case = f false rows

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t67-n100-f33-case-f-false-rows"></a>cpu-form-finalization | 13.5 ms | 13.5 ms | 13.5 ms | median | 32 |
| <a id="cpu-form-notarization-t67-n100-f33-case-f-false-rows"></a>cpu-form-notarization | 13.2 ms | 13.2 ms | 13.2 ms | median | 32 |
| <a id="tests-t67-n100-f33-case-f-false-rows"></a>tests | 2 | 2 | 2 | mean | 32 |

<a id="t67-n100-f33-case-f-false-shares"></a>

## t = 67, n = 100, f = 33, case = f false shares

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-form-finalization-t67-n100-f33-case-f-false-shares"></a>cpu-form-finalization | 27.1 ms | 24.2 ms | 31.1 ms | median | 32 |
| <a id="decodings-t67-n100-f33-case-f-false-shares"></a>decodings | 171 | 68 | 507 | mean | 32 |

<a id="t67-n100-f33-views512-parcels-direct-delay-ms20-mbit100"></a>

## t = 67, n = 100, f = 33, views = 512, parcels = direct, delay-ms = 20, mbit = 100

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="link-time-session-t67-n100-f33-views512-parcels-direct-delay-ms20-mbit100"></a>link-time-session | 16.3 s | 16.3 s | 16.3 s | median | 1 |

<a id="t67-n100-f33-views512-parcels-direct"></a>

## t = 67, n = 100, f = 33, views = 512, parcels = direct

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-views512-parcels-direct"></a>bytes-offline | 44 kB | 44 kB | 44 kB | mean | 512 |
| <a id="coordinator-bytes-offline-t67-n100-f33-views512-parcels-direct"></a>coordinator-bytes-offline | 342 kB | 342 kB | 342 kB | mean | 512 |

<a id="t67-n100-f33-views256"></a>

## t = 67, n = 100, f = 33, views = 256

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-views256"></a>bytes-offline | 45.8 kB | 45.8 kB | 45.8 kB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f33-views256"></a>coordinator-bytes-offline | 5.57 MB | 5.57 MB | 5.57 MB | mean | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-views256"></a>cpu-coordinator-offline | 40.8 ms | 40.8 ms | 40.8 ms | median | 256 |
| <a id="cpu-party-offline-t67-n100-f33-views256"></a>cpu-party-offline | 2.98 ms | 2.98 ms | 2.98 ms | median | 256 |
| <a id="in-bytes-offline-t67-n100-f33-views256"></a>in-bytes-offline | 62.6 kB | 62.6 kB | 62.6 kB | mean | 1 |
| <a id="store-t67-n100-f33-views256"></a>store | 12 kB | 12 kB | 12 kB | mean | 1 |

<a id="t67-n100-f33"></a>

## t = 67, n = 100, f = 33

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33"></a>accept | 1 | 1 | 1 | mean | 256 |
| <a id="cert-bytes-t67-n100-f33"></a>cert-bytes | 3.36 kB | 3.36 kB | 3.36 kB | mean | 1 |
| <a id="cert-bytes-notarization-t67-n100-f33"></a>cert-bytes-notarization | 223 kB | 223 kB | 223 kB | mean | 1 |
| <a id="cpu-form-finalization-t67-n100-f33"></a>cpu-form-finalization | 567 µs | 555 µs | 577 µs | median | 256 |
| <a id="cpu-form-notarization-t67-n100-f33"></a>cpu-form-notarization | 196 µs | 191 µs | 202 µs | median | 256 |
| <a id="cpu-read-notarization-t67-n100-f33"></a>cpu-read-notarization | 97 µs | 96 µs | 98.2 µs | median | 256 |
| <a id="cpu-vote-finalize-t67-n100-f33"></a>cpu-vote-finalize | 117 µs | 117 µs | 118 µs | median | 25600 |
| <a id="cpu-vote-notarize-t67-n100-f33"></a>cpu-vote-notarize | 138 µs | 137 µs | 138 µs | median | 25600 |
| <a id="hints-t67-n100-f33"></a>hints | 29.9 | 17 | 42 | mean | 256 |
| <a id="store-view-t67-n100-f33"></a>store-view | 12 kB | 12 kB | 12 kB | mean | 1 |
| <a id="verify-bytes-first-t67-n100-f33"></a>verify-bytes-first | 118 kB | 118 kB | 118 kB | mean | 1 |
| <a id="verify-time-known-t67-n100-f33"></a>verify-time-known | 28.2 µs | 28.2 µs | 28.3 µs | median | 7936 |
| <a id="vote-bytes-finalize-t67-n100-f33"></a>vote-bytes-finalize | 2.66 kB | 2.66 kB | 2.66 kB | mean | 1 |
| <a id="vote-bytes-notarize-t67-n100-f33"></a>vote-bytes-notarize | 5.24 kB | 5.24 kB | 5.24 kB | mean | 1 |
