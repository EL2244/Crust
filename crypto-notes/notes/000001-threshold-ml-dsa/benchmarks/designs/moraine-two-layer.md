# Measured costs: Two-layer Moraine

See the [page](../../ideas/aggregate/moraine-two-layer.md), [specification](../../specs/moraine-two-layer.md), [aggregate](../../code/aggregate/api), [aggregate-reference](../../code/aggregate/reference).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Costs of this design: *prove-time*: from checked signatures to an aggregate: the longest inner proof, the checks, any wraps and joins, and the outer proof, without set-up; *wall-setup-prover*: a prover builds its tables for the list, once; *wall-setup-aggregator*: an aggregator builds its circuits, once; *wall-register*: registration of the list; *wall-prove-inner*: the longest inner proof; *wall-check-inner*: the longest check of an inner proof; *wall-middle*: all checks, wraps and joins, one after another; *wall-aggregate*: the outer proof; *load-time*: loading the systems that serve a header; *inner-bytes*: an inner proof; *header-bytes*: the header; *peak-memory*: the greatest resident memory of one process that plays all parts once.

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh aggregate 17-of-25 67-of-100` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `d5fdfd2abfb1` | `cdcb789a3246` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh aggregate 683-of-1024 171-of-256` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `d5fdfd2abfb1` | `cdcb789a3246` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh aggregate-reference` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `94dd849f418b` | `cdcb789a3246` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh aggregate 4032-of-4032` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `d5fdfd2abfb1` | `cdcb789a3246` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh aggregate 10923-of-16128 form=module` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `d5fdfd2abfb1` | `cdcb789a3246` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh aggregate 10923-of-16128 form=ring` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `d5fdfd2abfb1` | `cdcb789a3246` |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 3.59 ms | 3.58 ms | 3.6 ms | median | 62 |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 3.49 ms | 3.48 ms | 3.51 ms | median | 62 |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 28.6 ms | 28.6 ms | 28.7 ms | median | 31 |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = small, build = portable

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 28.4 ms | 28.4 ms | 28.4 ms | median | 31 |

<a id="t17-n25-f16-form-level3-threads8-set-fast"></a>

## t = 17, n = 25, f = 16, form = level3, threads = 8, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-level3-threads8-set-fast"></a>prove-time | 2.34 s | 2.1 s | 2.48 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-level3-threads8-set-fast"></a>verify-bytes | 141 kB | 141 kB | 141 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-level3-threads8-set-fast"></a>verify-time | 1.36 ms | 1.35 ms | 1.37 ms | median | 124 |
| <a id="wall-aggregate-t17-n25-f16-form-level3-threads8-set-fast"></a>wall-aggregate | 2.18 s | 1.95 s | 2.33 s | median | 3 |

<a id="t17-n25-f16-form-level3-threads8-set-small"></a>

## t = 17, n = 25, f = 16, form = level3, threads = 8, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-level3-threads8-set-small"></a>prove-time | 4.19 s | 4.19 s | 4.22 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-level3-threads8-set-small"></a>verify-bytes | 137 kB | 136 kB | 137 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-level3-threads8-set-small"></a>verify-time | 1.34 ms | 1.33 ms | 1.34 ms | median | 124 |
| <a id="wall-aggregate-t17-n25-f16-form-level3-threads8-set-small"></a>wall-aggregate | 4.05 s | 4.05 s | 4.07 s | median | 3 |

<a id="t17-n25-f16-form-level3-threads8"></a>

## t = 17, n = 25, f = 16, form = level3, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t17-n25-f16-form-level3-threads8"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t17-n25-f16-form-level3-threads8"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t17-n25-f16-form-level3-threads8"></a>peak-memory | 703 MB | 703 MB | 703 MB | mean | 1 |
| <a id="wall-check-inner-t17-n25-f16-form-level3-threads8"></a>wall-check-inner | 5.9 ms | 5.87 ms | 5.96 ms | median | 3 |
| <a id="wall-prove-inner-t17-n25-f16-form-level3-threads8"></a>wall-prove-inner | 138 ms | 134 ms | 146 ms | median | 3 |
| <a id="wall-register-t17-n25-f16-form-level3-threads8"></a>wall-register | 1.19 s | 1.19 s | 1.21 s | median | 3 |
| <a id="wall-setup-aggregator-t17-n25-f16-form-level3-threads8"></a>wall-setup-aggregator | 1.34 s | 1.32 s | 1.34 s | median | 3 |
| <a id="wall-setup-prover-t17-n25-f16-form-level3-threads8"></a>wall-setup-prover | 1.23 s | 1.21 s | 1.23 s | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-each-set-fast"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = each, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-module-threads8-messages-each-set-fast"></a>prove-time | 636 ms | 633 ms | 649 ms | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 66.8 kB | 66.7 kB | 67 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-each-set-fast"></a>verify-time | 731 µs | 721 µs | 740 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 479 ms | 476 ms | 492 ms | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-each-set-small"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = each, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-module-threads8-messages-each-set-small"></a>prove-time | 2.79 s | 2.66 s | 3.36 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-module-threads8-messages-each-set-small"></a>verify-bytes | 59.5 kB | 59.3 kB | 59.6 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-each-set-small"></a>verify-time | 704 µs | 687 µs | 714 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 2.64 s | 2.51 s | 3.2 s | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-each"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t17-n25-f16-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t17-n25-f16-form-module-threads8-messages-each"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t17-n25-f16-form-module-threads8-messages-each"></a>peak-memory | 1.51 GB | 1.51 GB | 1.51 GB | mean | 1 |
| <a id="wall-check-inner-t17-n25-f16-form-module-threads8-messages-each"></a>wall-check-inner | 7.05 ms | 6.86 ms | 7.25 ms | median | 3 |
| <a id="wall-prove-inner-t17-n25-f16-form-module-threads8-messages-each"></a>wall-prove-inner | 151 ms | 147 ms | 153 ms | median | 3 |
| <a id="wall-register-t17-n25-f16-form-module-threads8-messages-each"></a>wall-register | 1.28 s | 1.28 s | 1.3 s | median | 3 |
| <a id="wall-setup-aggregator-t17-n25-f16-form-module-threads8-messages-each"></a>wall-setup-aggregator | 4.87 s | 4.84 s | 4.89 s | median | 3 |
| <a id="wall-setup-prover-t17-n25-f16-form-module-threads8-messages-each"></a>wall-setup-prover | 1.33 s | 1.31 s | 1.34 s | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-fast"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-module-threads8-messages-one-set-fast"></a>prove-time | 666 ms | 662 ms | 676 ms | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 66.8 kB | 66.4 kB | 67.1 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-fast"></a>verify-time | 728 µs | 709 µs | 733 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 484 ms | 480 ms | 507 ms | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-one-set-small"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-module-threads8-messages-one-set-small"></a>prove-time | 3.17 s | 2.98 s | 3.85 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-module-threads8-messages-one-set-small"></a>verify-bytes | 59.7 kB | 59.5 kB | 59.8 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-module-threads8-messages-one-set-small"></a>verify-time | 697 µs | 674 µs | 708 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 3.02 s | 2.81 s | 3.69 s | median | 3 |

<a id="t17-n25-f16-form-module-threads8-messages-one"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8, messages = one

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t17-n25-f16-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t17-n25-f16-form-module-threads8-messages-one"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t17-n25-f16-form-module-threads8-messages-one"></a>peak-memory | 1.44 GB | 1.44 GB | 1.44 GB | mean | 1 |
| <a id="wall-check-inner-t17-n25-f16-form-module-threads8-messages-one"></a>wall-check-inner | 6.86 ms | 6.81 ms | 6.87 ms | median | 3 |
| <a id="wall-prove-inner-t17-n25-f16-form-module-threads8-messages-one"></a>wall-prove-inner | 173 ms | 161 ms | 175 ms | median | 3 |
| <a id="wall-register-t17-n25-f16-form-module-threads8-messages-one"></a>wall-register | 1.28 s | 1.27 s | 1.3 s | median | 3 |
| <a id="wall-setup-aggregator-t17-n25-f16-form-module-threads8-messages-one"></a>wall-setup-aggregator | 4.82 s | 4.81 s | 4.83 s | median | 3 |
| <a id="wall-setup-prover-t17-n25-f16-form-module-threads8-messages-one"></a>wall-setup-prover | 1.33 s | 1.33 s | 1.34 s | median | 3 |

<a id="t17-n25-f16-form-module-threads8"></a>

## t = 17, n = 25, f = 16, form = module, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t17-n25-f16-form-module-threads8"></a>load-time | 124 ms | 123 ms | 125 ms | median | 31 |

<a id="t17-n25-f16-form-ring-threads8-messages-each-set-fast"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = each, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-ring-threads8-messages-each-set-fast"></a>prove-time | 633 ms | 613 ms | 650 ms | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 66.1 kB | 65.9 kB | 66.3 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-ring-threads8-messages-each-set-fast"></a>verify-time | 718 µs | 702 µs | 722 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 477 ms | 462 ms | 478 ms | median | 3 |

<a id="t17-n25-f16-form-ring-threads8-messages-each-set-small"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = each, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-ring-threads8-messages-each-set-small"></a>prove-time | 3.15 s | 2.91 s | 3.29 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 59.3 kB | 59.1 kB | 59.5 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-ring-threads8-messages-each-set-small"></a>verify-time | 692 µs | 673 µs | 699 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3 s | 2.74 s | 3.14 s | median | 3 |

<a id="t17-n25-f16-form-ring-threads8-messages-each"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t17-n25-f16-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t17-n25-f16-form-ring-threads8-messages-each"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t17-n25-f16-form-ring-threads8-messages-each"></a>peak-memory | 1.48 GB | 1.48 GB | 1.48 GB | mean | 1 |
| <a id="wall-check-inner-t17-n25-f16-form-ring-threads8-messages-each"></a>wall-check-inner | 6.49 ms | 6.46 ms | 6.82 ms | median | 3 |
| <a id="wall-prove-inner-t17-n25-f16-form-ring-threads8-messages-each"></a>wall-prove-inner | 148 ms | 144 ms | 166 ms | median | 3 |
| <a id="wall-register-t17-n25-f16-form-ring-threads8-messages-each"></a>wall-register | 1.19 s | 1.18 s | 1.21 s | median | 3 |
| <a id="wall-setup-aggregator-t17-n25-f16-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 4.44 s | 4.43 s | 4.47 s | median | 3 |
| <a id="wall-setup-prover-t17-n25-f16-form-ring-threads8-messages-each"></a>wall-setup-prover | 1.22 s | 1.22 s | 1.23 s | median | 3 |

<a id="t17-n25-f16-form-ring-threads8-messages-one-set-fast"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = one, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-ring-threads8-messages-one-set-fast"></a>prove-time | 615 ms | 612 ms | 630 ms | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 66.1 kB | 66 kB | 66.2 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-ring-threads8-messages-one-set-fast"></a>verify-time | 659 µs | 656 µs | 685 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 465 ms | 463 ms | 478 ms | median | 3 |

<a id="t17-n25-f16-form-ring-threads8-messages-one-set-small"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = one, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t17-n25-f16-form-ring-threads8-messages-one-set-small"></a>prove-time | 4.73 s | 4.08 s | 5 s | median | 3 |
| <a id="verify-bytes-t17-n25-f16-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 59.1 kB | 58.9 kB | 59.3 kB | mean | 3 |
| <a id="verify-time-t17-n25-f16-form-ring-threads8-messages-one-set-small"></a>verify-time | 648 µs | 632 µs | 672 µs | median | 248 |
| <a id="wall-aggregate-t17-n25-f16-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 4.58 s | 3.93 s | 4.85 s | median | 3 |

<a id="t17-n25-f16-form-ring-threads8-messages-one"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8, messages = one

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t17-n25-f16-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t17-n25-f16-form-ring-threads8-messages-one"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t17-n25-f16-form-ring-threads8-messages-one"></a>peak-memory | 1.46 GB | 1.46 GB | 1.46 GB | mean | 1 |
| <a id="wall-check-inner-t17-n25-f16-form-ring-threads8-messages-one"></a>wall-check-inner | 6.73 ms | 6.67 ms | 6.73 ms | median | 3 |
| <a id="wall-prove-inner-t17-n25-f16-form-ring-threads8-messages-one"></a>wall-prove-inner | 143 ms | 142 ms | 145 ms | median | 3 |
| <a id="wall-register-t17-n25-f16-form-ring-threads8-messages-one"></a>wall-register | 1.18 s | 1.18 s | 1.2 s | median | 3 |
| <a id="wall-setup-aggregator-t17-n25-f16-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 4.49 s | 4.46 s | 4.49 s | median | 3 |
| <a id="wall-setup-prover-t17-n25-f16-form-ring-threads8-messages-one"></a>wall-setup-prover | 1.21 s | 1.2 s | 1.22 s | median | 3 |

<a id="t17-n25-f16-form-ring-threads8"></a>

## t = 17, n = 25, f = 16, form = ring, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t17-n25-f16-form-ring-threads8"></a>load-time | 119 ms | 119 ms | 120 ms | median | 31 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 3.6 ms | 3.59 ms | 3.61 ms | median | 62 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 3.5 ms | 3.49 ms | 3.5 ms | median | 62 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 28.6 ms | 28.6 ms | 28.6 ms | median | 31 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = small, build = portable

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 28.4 ms | 28.4 ms | 28.4 ms | median | 31 |

<a id="t67-n100-f66-form-level3-threads8-set-fast"></a>

## t = 67, n = 100, f = 66, form = level3, threads = 8, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-level3-threads8-set-fast"></a>prove-time | 1.76 s | 1.69 s | 1.77 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-level3-threads8-set-fast"></a>verify-bytes | 141 kB | 141 kB | 141 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-level3-threads8-set-fast"></a>verify-time | 1.39 ms | 1.39 ms | 1.4 ms | median | 124 |
| <a id="wall-aggregate-t67-n100-f66-form-level3-threads8-set-fast"></a>wall-aggregate | 1.62 s | 1.54 s | 1.62 s | median | 3 |

<a id="t67-n100-f66-form-level3-threads8-set-small"></a>

## t = 67, n = 100, f = 66, form = level3, threads = 8, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-level3-threads8-set-small"></a>prove-time | 4.22 s | 4.19 s | 4.22 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-level3-threads8-set-small"></a>verify-bytes | 137 kB | 136 kB | 137 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-level3-threads8-set-small"></a>verify-time | 1.39 ms | 1.38 ms | 1.39 ms | median | 124 |
| <a id="wall-aggregate-t67-n100-f66-form-level3-threads8-set-small"></a>wall-aggregate | 4.06 s | 4.03 s | 4.06 s | median | 3 |

<a id="t67-n100-f66-form-level3-threads8"></a>

## t = 67, n = 100, f = 66, form = level3, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t67-n100-f66-form-level3-threads8"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t67-n100-f66-form-level3-threads8"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t67-n100-f66-form-level3-threads8"></a>peak-memory | 766 MB | 766 MB | 766 MB | mean | 1 |
| <a id="wall-check-inner-t67-n100-f66-form-level3-threads8"></a>wall-check-inner | 5.87 ms | 5.87 ms | 6.03 ms | median | 3 |
| <a id="wall-prove-inner-t67-n100-f66-form-level3-threads8"></a>wall-prove-inner | 158 ms | 147 ms | 158 ms | median | 3 |
| <a id="wall-register-t67-n100-f66-form-level3-threads8"></a>wall-register | 1.21 s | 1.21 s | 1.22 s | median | 3 |
| <a id="wall-setup-aggregator-t67-n100-f66-form-level3-threads8"></a>wall-setup-aggregator | 1.36 s | 1.36 s | 1.37 s | median | 3 |
| <a id="wall-setup-prover-t67-n100-f66-form-level3-threads8"></a>wall-setup-prover | 1.26 s | 1.24 s | 1.26 s | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-each-set-fast"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = each, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-module-threads8-messages-each-set-fast"></a>prove-time | 669 ms | 665 ms | 674 ms | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 66.9 kB | 66.8 kB | 67.1 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-each-set-fast"></a>verify-time | 737 µs | 723 µs | 746 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 495 ms | 491 ms | 502 ms | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-each-set-small"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = each, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-module-threads8-messages-each-set-small"></a>prove-time | 2.97 s | 2.83 s | 3.52 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-module-threads8-messages-each-set-small"></a>verify-bytes | 59.5 kB | 59.3 kB | 59.7 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-each-set-small"></a>verify-time | 703 µs | 679 µs | 721 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 2.8 s | 2.65 s | 3.35 s | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-each"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t67-n100-f66-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t67-n100-f66-form-module-threads8-messages-each"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t67-n100-f66-form-module-threads8-messages-each"></a>peak-memory | 1.57 GB | 1.57 GB | 1.57 GB | mean | 1 |
| <a id="wall-check-inner-t67-n100-f66-form-module-threads8-messages-each"></a>wall-check-inner | 7.39 ms | 7.13 ms | 7.96 ms | median | 3 |
| <a id="wall-prove-inner-t67-n100-f66-form-module-threads8-messages-each"></a>wall-prove-inner | 167 ms | 160 ms | 172 ms | median | 3 |
| <a id="wall-register-t67-n100-f66-form-module-threads8-messages-each"></a>wall-register | 1.3 s | 1.3 s | 1.32 s | median | 3 |
| <a id="wall-setup-aggregator-t67-n100-f66-form-module-threads8-messages-each"></a>wall-setup-aggregator | 4.9 s | 4.89 s | 4.94 s | median | 3 |
| <a id="wall-setup-prover-t67-n100-f66-form-module-threads8-messages-each"></a>wall-setup-prover | 1.34 s | 1.32 s | 1.36 s | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-fast"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-module-threads8-messages-one-set-fast"></a>prove-time | 644 ms | 639 ms | 691 ms | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 66.9 kB | 66.6 kB | 67.2 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-fast"></a>verify-time | 715 µs | 697 µs | 733 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 482 ms | 480 ms | 532 ms | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-one-set-small"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-module-threads8-messages-one-set-small"></a>prove-time | 3.03 s | 3 s | 3.24 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-module-threads8-messages-one-set-small"></a>verify-bytes | 59.5 kB | 59.3 kB | 59.6 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-module-threads8-messages-one-set-small"></a>verify-time | 696 µs | 679 µs | 702 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 2.87 s | 2.85 s | 3.09 s | median | 3 |

<a id="t67-n100-f66-form-module-threads8-messages-one"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8, messages = one

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t67-n100-f66-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t67-n100-f66-form-module-threads8-messages-one"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t67-n100-f66-form-module-threads8-messages-one"></a>peak-memory | 1.56 GB | 1.56 GB | 1.56 GB | mean | 1 |
| <a id="wall-check-inner-t67-n100-f66-form-module-threads8-messages-one"></a>wall-check-inner | 6.77 ms | 6.71 ms | 6.82 ms | median | 3 |
| <a id="wall-prove-inner-t67-n100-f66-form-module-threads8-messages-one"></a>wall-prove-inner | 149 ms | 148 ms | 152 ms | median | 3 |
| <a id="wall-register-t67-n100-f66-form-module-threads8-messages-one"></a>wall-register | 1.3 s | 1.29 s | 1.32 s | median | 3 |
| <a id="wall-setup-aggregator-t67-n100-f66-form-module-threads8-messages-one"></a>wall-setup-aggregator | 4.8 s | 4.8 s | 4.8 s | median | 3 |
| <a id="wall-setup-prover-t67-n100-f66-form-module-threads8-messages-one"></a>wall-setup-prover | 1.32 s | 1.31 s | 1.34 s | median | 3 |

<a id="t67-n100-f66-form-module-threads8"></a>

## t = 67, n = 100, f = 66, form = module, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t67-n100-f66-form-module-threads8"></a>load-time | 129 ms | 128 ms | 129 ms | median | 31 |

<a id="t67-n100-f66-form-ring-threads8-messages-each-set-fast"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = each, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-ring-threads8-messages-each-set-fast"></a>prove-time | 645 ms | 632 ms | 662 ms | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 66.3 kB | 65.9 kB | 66.8 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-ring-threads8-messages-each-set-fast"></a>verify-time | 723 µs | 687 µs | 733 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 476 ms | 469 ms | 486 ms | median | 3 |

<a id="t67-n100-f66-form-ring-threads8-messages-each-set-small"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = each, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-ring-threads8-messages-each-set-small"></a>prove-time | 3.43 s | 2.98 s | 3.45 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 59 kB | 58.5 kB | 59.3 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-ring-threads8-messages-each-set-small"></a>verify-time | 689 µs | 667 µs | 707 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3.25 s | 2.8 s | 3.28 s | median | 3 |

<a id="t67-n100-f66-form-ring-threads8-messages-each"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = each

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t67-n100-f66-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t67-n100-f66-form-ring-threads8-messages-each"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t67-n100-f66-form-ring-threads8-messages-each"></a>peak-memory | 1.5 GB | 1.5 GB | 1.5 GB | mean | 1 |
| <a id="wall-check-inner-t67-n100-f66-form-ring-threads8-messages-each"></a>wall-check-inner | 6.59 ms | 6.4 ms | 6.59 ms | median | 3 |
| <a id="wall-prove-inner-t67-n100-f66-form-ring-threads8-messages-each"></a>wall-prove-inner | 163 ms | 156 ms | 169 ms | median | 3 |
| <a id="wall-register-t67-n100-f66-form-ring-threads8-messages-each"></a>wall-register | 1.2 s | 1.2 s | 1.22 s | median | 3 |
| <a id="wall-setup-aggregator-t67-n100-f66-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 4.44 s | 4.42 s | 4.48 s | median | 3 |
| <a id="wall-setup-prover-t67-n100-f66-form-ring-threads8-messages-each"></a>wall-setup-prover | 1.26 s | 1.25 s | 1.26 s | median | 3 |

<a id="t67-n100-f66-form-ring-threads8-messages-one-set-fast"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = one, set = fast

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-ring-threads8-messages-one-set-fast"></a>prove-time | 636 ms | 623 ms | 644 ms | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 66.3 kB | 66.1 kB | 66.4 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-ring-threads8-messages-one-set-fast"></a>verify-time | 699 µs | 676 µs | 708 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 474 ms | 471 ms | 476 ms | median | 3 |

<a id="t67-n100-f66-form-ring-threads8-messages-one-set-small"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = one, set = small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t67-n100-f66-form-ring-threads8-messages-one-set-small"></a>prove-time | 4.51 s | 3.69 s | 4.67 s | median | 3 |
| <a id="verify-bytes-t67-n100-f66-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 58.9 kB | 58.7 kB | 59.1 kB | mean | 3 |
| <a id="verify-time-t67-n100-f66-form-ring-threads8-messages-one-set-small"></a>verify-time | 667 µs | 637 µs | 685 µs | median | 248 |
| <a id="wall-aggregate-t67-n100-f66-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 4.34 s | 3.52 s | 4.51 s | median | 3 |

<a id="t67-n100-f66-form-ring-threads8-messages-one"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8, messages = one

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t67-n100-f66-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t67-n100-f66-form-ring-threads8-messages-one"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t67-n100-f66-form-ring-threads8-messages-one"></a>peak-memory | 1.49 GB | 1.49 GB | 1.49 GB | mean | 1 |
| <a id="wall-check-inner-t67-n100-f66-form-ring-threads8-messages-one"></a>wall-check-inner | 6.72 ms | 6.64 ms | 7.14 ms | median | 3 |
| <a id="wall-prove-inner-t67-n100-f66-form-ring-threads8-messages-one"></a>wall-prove-inner | 155 ms | 145 ms | 160 ms | median | 3 |
| <a id="wall-register-t67-n100-f66-form-ring-threads8-messages-one"></a>wall-register | 1.23 s | 1.22 s | 1.24 s | median | 3 |
| <a id="wall-setup-aggregator-t67-n100-f66-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 4.51 s | 4.51 s | 4.57 s | median | 3 |
| <a id="wall-setup-prover-t67-n100-f66-form-ring-threads8-messages-one"></a>wall-setup-prover | 1.26 s | 1.26 s | 1.26 s | median | 3 |

<a id="t67-n100-f66-form-ring-threads8"></a>

## t = 67, n = 100, f = 66, form = ring, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t67-n100-f66-form-ring-threads8"></a>load-time | 120 ms | 120 ms | 121 ms | median | 31 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 3.61 ms | 3.59 ms | 3.66 ms | median | 62 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 3.51 ms | 3.49 ms | 3.57 ms | median | 62 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 28.4 ms | 28.4 ms | 28.5 ms | median | 31 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = small, build = portable

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 28.2 ms | 28.2 ms | 28.3 ms | median | 31 |

<a id="t171-n256-f170-form-level3-threads8-set-fast"></a>

## t = 171, n = 256, f = 170, form = level3, threads = 8, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-level3-threads8-set-fast"></a>prove-time | 1.62 s | 1.61 s | 1.67 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-level3-threads8-set-fast"></a>verify-bytes | 141 kB | 140 kB | 141 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-level3-threads8-set-fast"></a>verify-time | 1.36 ms | 1.36 ms | 1.37 ms | median | 124 |
| <a id="wall-aggregate-t171-n256-f170-form-level3-threads8-set-fast"></a>wall-aggregate | 1.44 s | 1.44 s | 1.5 s | median | 3 |

<a id="t171-n256-f170-form-level3-threads8-set-small"></a>

## t = 171, n = 256, f = 170, form = level3, threads = 8, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-level3-threads8-set-small"></a>prove-time | 4.25 s | 4.22 s | 4.27 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-level3-threads8-set-small"></a>verify-bytes | 137 kB | 136 kB | 137 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-level3-threads8-set-small"></a>verify-time | 1.35 ms | 1.34 ms | 1.36 ms | median | 124 |
| <a id="wall-aggregate-t171-n256-f170-form-level3-threads8-set-small"></a>wall-aggregate | 4.08 s | 4.05 s | 4.09 s | median | 3 |

<a id="t171-n256-f170-form-level3-threads8"></a>

## t = 171, n = 256, f = 170, form = level3, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t171-n256-f170-form-level3-threads8"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t171-n256-f170-form-level3-threads8"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t171-n256-f170-form-level3-threads8"></a>peak-memory | 860 MB | 860 MB | 860 MB | mean | 1 |
| <a id="wall-check-inner-t171-n256-f170-form-level3-threads8"></a>wall-check-inner | 5.93 ms | 5.88 ms | 6.07 ms | median | 3 |
| <a id="wall-prove-inner-t171-n256-f170-form-level3-threads8"></a>wall-prove-inner | 174 ms | 168 ms | 178 ms | median | 3 |
| <a id="wall-register-t171-n256-f170-form-level3-threads8"></a>wall-register | 1.22 s | 1.21 s | 1.24 s | median | 3 |
| <a id="wall-setup-aggregator-t171-n256-f170-form-level3-threads8"></a>wall-setup-aggregator | 1.35 s | 1.33 s | 1.36 s | median | 3 |
| <a id="wall-setup-prover-t171-n256-f170-form-level3-threads8"></a>wall-setup-prover | 1.26 s | 1.25 s | 1.27 s | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-each-set-fast"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = each, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-module-threads8-messages-each-set-fast"></a>prove-time | 712 ms | 690 ms | 741 ms | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 66.7 kB | 66.6 kB | 67 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-each-set-fast"></a>verify-time | 754 µs | 742 µs | 762 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 531 ms | 512 ms | 540 ms | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-each-set-small"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = each, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-module-threads8-messages-each-set-small"></a>prove-time | 4.02 s | 3.49 s | 5.16 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-module-threads8-messages-each-set-small"></a>verify-bytes | 59.2 kB | 59.1 kB | 59.4 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-each-set-small"></a>verify-time | 724 µs | 715 µs | 734 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 3.8 s | 3.29 s | 4.96 s | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-each"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = each

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t171-n256-f170-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t171-n256-f170-form-module-threads8-messages-each"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t171-n256-f170-form-module-threads8-messages-each"></a>peak-memory | 1.68 GB | 1.68 GB | 1.68 GB | mean | 1 |
| <a id="wall-check-inner-t171-n256-f170-form-module-threads8-messages-each"></a>wall-check-inner | 6.62 ms | 6.57 ms | 6.62 ms | median | 3 |
| <a id="wall-prove-inner-t171-n256-f170-form-module-threads8-messages-each"></a>wall-prove-inner | 174 ms | 171 ms | 194 ms | median | 3 |
| <a id="wall-register-t171-n256-f170-form-module-threads8-messages-each"></a>wall-register | 1.35 s | 1.34 s | 1.35 s | median | 3 |
| <a id="wall-setup-aggregator-t171-n256-f170-form-module-threads8-messages-each"></a>wall-setup-aggregator | 4.69 s | 4.69 s | 4.71 s | median | 3 |
| <a id="wall-setup-prover-t171-n256-f170-form-module-threads8-messages-each"></a>wall-setup-prover | 1.35 s | 1.35 s | 1.37 s | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-fast"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-module-threads8-messages-one-set-fast"></a>prove-time | 639 ms | 629 ms | 655 ms | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 66.5 kB | 66.1 kB | 66.8 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-fast"></a>verify-time | 722 µs | 710 µs | 733 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 469 ms | 467 ms | 472 ms | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-one-set-small"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-module-threads8-messages-one-set-small"></a>prove-time | 3.58 s | 3.14 s | 3.82 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-module-threads8-messages-one-set-small"></a>verify-bytes | 59.7 kB | 59.3 kB | 60 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-module-threads8-messages-one-set-small"></a>verify-time | 702 µs | 686 µs | 713 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 3.38 s | 2.95 s | 3.65 s | median | 3 |

<a id="t171-n256-f170-form-module-threads8-messages-one"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8, messages = one

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t171-n256-f170-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t171-n256-f170-form-module-threads8-messages-one"></a>inner-bytes | 696 kB | 696 kB | 696 kB | mean | 1 |
| <a id="peak-memory-t171-n256-f170-form-module-threads8-messages-one"></a>peak-memory | 1.71 GB | 1.71 GB | 1.71 GB | mean | 1 |
| <a id="wall-check-inner-t171-n256-f170-form-module-threads8-messages-one"></a>wall-check-inner | 6.78 ms | 6.67 ms | 6.83 ms | median | 3 |
| <a id="wall-prove-inner-t171-n256-f170-form-module-threads8-messages-one"></a>wall-prove-inner | 168 ms | 156 ms | 179 ms | median | 3 |
| <a id="wall-register-t171-n256-f170-form-module-threads8-messages-one"></a>wall-register | 1.35 s | 1.34 s | 1.55 s | median | 3 |
| <a id="wall-setup-aggregator-t171-n256-f170-form-module-threads8-messages-one"></a>wall-setup-aggregator | 4.76 s | 4.75 s | 4.76 s | median | 3 |
| <a id="wall-setup-prover-t171-n256-f170-form-module-threads8-messages-one"></a>wall-setup-prover | 1.35 s | 1.35 s | 1.36 s | median | 3 |

<a id="t171-n256-f170-form-module-threads8"></a>

## t = 171, n = 256, f = 170, form = module, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t171-n256-f170-form-module-threads8"></a>load-time | 129 ms | 128 ms | 130 ms | median | 31 |

<a id="t171-n256-f170-form-ring-threads8-messages-each-set-fast"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = each, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-ring-threads8-messages-each-set-fast"></a>prove-time | 648 ms | 629 ms | 653 ms | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 66.2 kB | 66 kB | 66.4 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-ring-threads8-messages-each-set-fast"></a>verify-time | 695 µs | 671 µs | 723 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 462 ms | 455 ms | 472 ms | median | 3 |

<a id="t171-n256-f170-form-ring-threads8-messages-each-set-small"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = each, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-ring-threads8-messages-each-set-small"></a>prove-time | 3.85 s | 3.34 s | 4.05 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 59.3 kB | 59.2 kB | 59.6 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-ring-threads8-messages-each-set-small"></a>verify-time | 661 µs | 645 µs | 687 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3.68 s | 3.17 s | 3.87 s | median | 3 |

<a id="t171-n256-f170-form-ring-threads8-messages-each"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = each

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t171-n256-f170-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t171-n256-f170-form-ring-threads8-messages-each"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t171-n256-f170-form-ring-threads8-messages-each"></a>peak-memory | 1.6 GB | 1.6 GB | 1.6 GB | mean | 1 |
| <a id="wall-check-inner-t171-n256-f170-form-ring-threads8-messages-each"></a>wall-check-inner | 6.64 ms | 6.6 ms | 6.69 ms | median | 3 |
| <a id="wall-prove-inner-t171-n256-f170-form-ring-threads8-messages-each"></a>wall-prove-inner | 169 ms | 163 ms | 174 ms | median | 3 |
| <a id="wall-register-t171-n256-f170-form-ring-threads8-messages-each"></a>wall-register | 1.21 s | 1.21 s | 1.24 s | median | 3 |
| <a id="wall-setup-aggregator-t171-n256-f170-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 4.5 s | 4.45 s | 4.54 s | median | 3 |
| <a id="wall-setup-prover-t171-n256-f170-form-ring-threads8-messages-each"></a>wall-setup-prover | 1.25 s | 1.25 s | 1.28 s | median | 3 |

<a id="t171-n256-f170-form-ring-threads8-messages-one-set-fast"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = one, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-ring-threads8-messages-one-set-fast"></a>prove-time | 659 ms | 640 ms | 708 ms | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 66.4 kB | 66.2 kB | 66.5 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-ring-threads8-messages-one-set-fast"></a>verify-time | 717 µs | 706 µs | 728 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 487 ms | 472 ms | 522 ms | median | 3 |

<a id="t171-n256-f170-form-ring-threads8-messages-one-set-small"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = one, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t171-n256-f170-form-ring-threads8-messages-one-set-small"></a>prove-time | 4.2 s | 3.42 s | 4.48 s | median | 3 |
| <a id="verify-bytes-t171-n256-f170-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 59.1 kB | 58.9 kB | 59.3 kB | mean | 3 |
| <a id="verify-time-t171-n256-f170-form-ring-threads8-messages-one-set-small"></a>verify-time | 686 µs | 675 µs | 694 µs | median | 248 |
| <a id="wall-aggregate-t171-n256-f170-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 4.04 s | 3.26 s | 4.3 s | median | 3 |

<a id="t171-n256-f170-form-ring-threads8-messages-one"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8, messages = one

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t171-n256-f170-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t171-n256-f170-form-ring-threads8-messages-one"></a>inner-bytes | 635 kB | 635 kB | 635 kB | mean | 1 |
| <a id="peak-memory-t171-n256-f170-form-ring-threads8-messages-one"></a>peak-memory | 1.55 GB | 1.55 GB | 1.55 GB | mean | 1 |
| <a id="wall-check-inner-t171-n256-f170-form-ring-threads8-messages-one"></a>wall-check-inner | 6.56 ms | 6.55 ms | 6.64 ms | median | 3 |
| <a id="wall-prove-inner-t171-n256-f170-form-ring-threads8-messages-one"></a>wall-prove-inner | 166 ms | 161 ms | 179 ms | median | 3 |
| <a id="wall-register-t171-n256-f170-form-ring-threads8-messages-one"></a>wall-register | 1.25 s | 1.25 s | 1.26 s | median | 3 |
| <a id="wall-setup-aggregator-t171-n256-f170-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 4.47 s | 4.46 s | 4.54 s | median | 3 |
| <a id="wall-setup-prover-t171-n256-f170-form-ring-threads8-messages-one"></a>wall-setup-prover | 1.29 s | 1.28 s | 1.3 s | median | 3 |

<a id="t171-n256-f170-form-ring-threads8"></a>

## t = 171, n = 256, f = 170, form = ring, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t171-n256-f170-form-ring-threads8"></a>load-time | 125 ms | 125 ms | 126 ms | median | 31 |

<a id="verifier-reference-n256-t171"></a>

## verifier = reference, n = 256, t = 171

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-verifier-reference-n256-t171"></a>verify-bytes | 59.4 kB | 59.4 kB | 59.4 kB | mean | 1 |
| <a id="verify-time-verifier-reference-n256-t171"></a>verify-time | 357 ms | 357 ms | 357 ms | median | 31 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 3.7 ms | 3.69 ms | 3.71 ms | median | 62 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 3.6 ms | 3.59 ms | 3.61 ms | median | 62 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 29.9 ms | 29.9 ms | 29.9 ms | median | 31 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = small, build = portable

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 29.7 ms | 29.7 ms | 29.7 ms | median | 31 |

<a id="t683-n1024-f682-form-level3-threads8-set-fast"></a>

## t = 683, n = 1024, f = 682, form = level3, threads = 8, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-level3-threads8-set-fast"></a>prove-time | 2.06 s | 2.06 s | 2.08 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-level3-threads8-set-fast"></a>verify-bytes | 143 kB | 142 kB | 143 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-level3-threads8-set-fast"></a>verify-time | 1.43 ms | 1.43 ms | 1.44 ms | median | 124 |
| <a id="wall-aggregate-t683-n1024-f682-form-level3-threads8-set-fast"></a>wall-aggregate | 1.71 s | 1.65 s | 1.71 s | median | 3 |

<a id="t683-n1024-f682-form-level3-threads8-set-small"></a>

## t = 683, n = 1024, f = 682, form = level3, threads = 8, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-level3-threads8-set-small"></a>prove-time | 4.98 s | 4.95 s | 5.04 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-level3-threads8-set-small"></a>verify-bytes | 139 kB | 139 kB | 139 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-level3-threads8-set-small"></a>verify-time | 1.42 ms | 1.42 ms | 1.43 ms | median | 124 |
| <a id="wall-aggregate-t683-n1024-f682-form-level3-threads8-set-small"></a>wall-aggregate | 4.59 s | 4.59 s | 4.62 s | median | 3 |

<a id="t683-n1024-f682-form-level3-threads8"></a>

## t = 683, n = 1024, f = 682, form = level3, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-level3-threads8"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-level3-threads8"></a>inner-bytes | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-level3-threads8"></a>peak-memory | 1.51 GB | 1.51 GB | 1.51 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-level3-threads8"></a>wall-check-inner | 7.25 ms | 7.17 ms | 7.39 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-level3-threads8"></a>wall-prove-inner | 382 ms | 360 ms | 416 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-level3-threads8"></a>wall-register | 2.03 s | 2.02 s | 2.09 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-level3-threads8"></a>wall-setup-aggregator | 1.35 s | 1.33 s | 1.38 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-level3-threads8"></a>wall-setup-prover | 2.13 s | 2.12 s | 2.21 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-each-set-fast"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = each, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-each-set-fast"></a>prove-time | 988 ms | 951 ms | 1 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 67.9 kB | 67.7 kB | 68.2 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-each-set-fast"></a>verify-time | 817 µs | 811 µs | 825 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 551 ms | 545 ms | 559 ms | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-each-set-small"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = each, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-each-set-small"></a>prove-time | 3.58 s | 3.38 s | 3.59 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-each-set-small"></a>verify-bytes | 60.9 kB | 60.8 kB | 61.1 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-each-set-small"></a>verify-time | 783 µs | 772 µs | 791 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 3.14 s | 2.94 s | 3.19 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-each"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = each

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-module-threads8-messages-each"></a>inner-bytes | 820 kB | 820 kB | 820 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-module-threads8-messages-each"></a>peak-memory | 2.42 GB | 2.42 GB | 2.42 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-module-threads8-messages-each"></a>wall-check-inner | 8.57 ms | 8.24 ms | 8.66 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-module-threads8-messages-each"></a>wall-prove-inner | 429 ms | 398 ms | 432 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-module-threads8-messages-each"></a>wall-register | 2.18 s | 2.17 s | 2.21 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-module-threads8-messages-each"></a>wall-setup-aggregator | 4.88 s | 4.86 s | 4.9 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-module-threads8-messages-each"></a>wall-setup-prover | 2.41 s | 2.4 s | 2.41 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-fast"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, proofs = 4, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-fast"></a>prove-time | 1.56 s | 1.53 s | 1.6 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-fast"></a>verify-bytes | 81.1 kB | 80.9 kB | 81.2 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-fast"></a>verify-time | 840 µs | 828 µs | 853 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-fast"></a>wall-aggregate | 1.16 s | 1.15 s | 1.21 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-small"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, proofs = 4, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-small"></a>prove-time | 3.37 s | 3.35 s | 3.59 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-small"></a>verify-bytes | 75 kB | 74.9 kB | 75.3 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-small"></a>verify-time | 815 µs | 802 µs | 824 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-one-proofs4-set-small"></a>wall-aggregate | 3.02 s | 2.97 s | 3.23 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, proofs = 4

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>inner-bytes | 820 kB | 820 kB | 820 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>peak-memory | 2.14 GB | 2.14 GB | 2.14 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>wall-check-inner | 7.9 ms | 7.9 ms | 8.23 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>wall-prove-inner | 349 ms | 333 ms | 359 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>wall-register | 2.25 s | 2.25 s | 2.27 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>wall-setup-aggregator | 4.98 s | 4.97 s | 5 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-module-threads8-messages-one-proofs4"></a>wall-setup-prover | 2.46 s | 2.42 s | 2.47 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-fast"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-one-set-fast"></a>prove-time | 985 ms | 941 ms | 987 ms | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 68.4 kB | 68.2 kB | 68.5 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-fast"></a>verify-time | 759 µs | 748 µs | 769 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 536 ms | 529 ms | 536 ms | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one-set-small"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-module-threads8-messages-one-set-small"></a>prove-time | 3.81 s | 3.44 s | 4.01 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-module-threads8-messages-one-set-small"></a>verify-bytes | 60.8 kB | 60.7 kB | 60.8 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-module-threads8-messages-one-set-small"></a>verify-time | 728 µs | 723 µs | 741 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 3.36 s | 2.98 s | 3.61 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8-messages-one"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8, messages = one

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-module-threads8-messages-one"></a>inner-bytes | 820 kB | 820 kB | 820 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-module-threads8-messages-one"></a>peak-memory | 2.55 GB | 2.55 GB | 2.55 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-module-threads8-messages-one"></a>wall-check-inner | 8.41 ms | 8.29 ms | 8.5 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-module-threads8-messages-one"></a>wall-prove-inner | 445 ms | 398 ms | 449 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-module-threads8-messages-one"></a>wall-register | 2.23 s | 2.22 s | 2.24 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-module-threads8-messages-one"></a>wall-setup-aggregator | 4.92 s | 4.92 s | 4.94 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-module-threads8-messages-one"></a>wall-setup-prover | 2.36 s | 2.34 s | 2.38 s | median | 3 |

<a id="t683-n1024-f682-form-module-threads8"></a>

## t = 683, n = 1024, f = 682, form = module, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t683-n1024-f682-form-module-threads8"></a>load-time | 138 ms | 138 ms | 139 ms | median | 31 |

<a id="t683-n1024-f682-form-ring-threads8-messages-each-set-fast"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = each, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-each-set-fast"></a>prove-time | 946 ms | 919 ms | 962 ms | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 67.8 kB | 67.8 kB | 67.9 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-each-set-fast"></a>verify-time | 818 µs | 811 µs | 825 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 517 ms | 515 ms | 552 ms | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-each-set-small"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = each, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-each-set-small"></a>prove-time | 3.48 s | 3.3 s | 3.55 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 60.5 kB | 60.4 kB | 60.6 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-each-set-small"></a>verify-time | 793 µs | 788 µs | 798 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3.1 s | 2.89 s | 3.16 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-each"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = each

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-ring-threads8-messages-each"></a>inner-bytes | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-ring-threads8-messages-each"></a>peak-memory | 2.42 GB | 2.42 GB | 2.42 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-ring-threads8-messages-each"></a>wall-check-inner | 7.91 ms | 7.9 ms | 8.02 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-ring-threads8-messages-each"></a>wall-prove-inner | 383 ms | 376 ms | 402 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-ring-threads8-messages-each"></a>wall-register | 2.01 s | 2.01 s | 2.04 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 4.74 s | 4.66 s | 4.75 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-ring-threads8-messages-each"></a>wall-setup-prover | 2.21 s | 2.17 s | 2.24 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-fast"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one, proofs = 4, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-fast"></a>prove-time | 1.51 s | 1.49 s | 1.52 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-fast"></a>verify-bytes | 81 kB | 80.6 kB | 81.3 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-fast"></a>verify-time | 798 µs | 768 µs | 811 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-fast"></a>wall-aggregate | 1.16 s | 1.15 s | 1.16 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-small"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one, proofs = 4, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-small"></a>prove-time | 3.19 s | 3.16 s | 3.9 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-small"></a>verify-bytes | 74.5 kB | 74.3 kB | 74.8 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-small"></a>verify-time | 764 µs | 755 µs | 803 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-one-proofs4-set-small"></a>wall-aggregate | 2.82 s | 2.81 s | 3.54 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one, proofs = 4

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>inner-bytes | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>peak-memory | 2.06 GB | 2.06 GB | 2.06 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>wall-check-inner | 7.48 ms | 7.46 ms | 7.57 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>wall-prove-inner | 321 ms | 306 ms | 333 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>wall-register | 2.02 s | 2.01 s | 2.05 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>wall-setup-aggregator | 4.74 s | 4.74 s | 4.76 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-ring-threads8-messages-one-proofs4"></a>wall-setup-prover | 2.21 s | 2.17 s | 2.23 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one-set-fast"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one, set = fast

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-one-set-fast"></a>prove-time | 932 ms | 904 ms | 964 ms | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 67.8 kB | 67.5 kB | 68 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-one-set-fast"></a>verify-time | 761 µs | 747 µs | 768 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 525 ms | 511 ms | 550 ms | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one-set-small"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one, set = small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t683-n1024-f682-form-ring-threads8-messages-one-set-small"></a>prove-time | 3.08 s | 3.08 s | 3.58 s | median | 3 |
| <a id="verify-bytes-t683-n1024-f682-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 60.2 kB | 60.1 kB | 60.5 kB | mean | 3 |
| <a id="verify-time-t683-n1024-f682-form-ring-threads8-messages-one-set-small"></a>verify-time | 725 µs | 719 µs | 737 µs | median | 248 |
| <a id="wall-aggregate-t683-n1024-f682-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 2.71 s | 2.68 s | 3.18 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8-messages-one"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8, messages = one

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t683-n1024-f682-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t683-n1024-f682-form-ring-threads8-messages-one"></a>inner-bytes | 757 kB | 757 kB | 757 kB | mean | 1 |
| <a id="peak-memory-t683-n1024-f682-form-ring-threads8-messages-one"></a>peak-memory | 2.37 GB | 2.37 GB | 2.37 GB | mean | 1 |
| <a id="wall-check-inner-t683-n1024-f682-form-ring-threads8-messages-one"></a>wall-check-inner | 7.62 ms | 7.57 ms | 7.74 ms | median | 3 |
| <a id="wall-prove-inner-t683-n1024-f682-form-ring-threads8-messages-one"></a>wall-prove-inner | 414 ms | 379 ms | 421 ms | median | 3 |
| <a id="wall-register-t683-n1024-f682-form-ring-threads8-messages-one"></a>wall-register | 2.02 s | 2.02 s | 2.04 s | median | 3 |
| <a id="wall-setup-aggregator-t683-n1024-f682-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 4.72 s | 4.69 s | 4.79 s | median | 3 |
| <a id="wall-setup-prover-t683-n1024-f682-form-ring-threads8-messages-one"></a>wall-setup-prover | 2.14 s | 2.13 s | 2.19 s | median | 3 |

<a id="t683-n1024-f682-form-ring-threads8"></a>

## t = 683, n = 1024, f = 682, form = ring, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t683-n1024-f682-form-ring-threads8"></a>load-time | 135 ms | 135 ms | 137 ms | median | 31 |

<a id="verifier-reference-n1024-t683"></a>

## verifier = reference, n = 1024, t = 683

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-verifier-reference-n1024-t683"></a>verify-bytes | 60.9 kB | 60.9 kB | 60.9 kB | mean | 1 |
| <a id="verify-time-verifier-reference-n1024-t683"></a>verify-time | 378 ms | 377 ms | 378 ms | median | 31 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 4.31 ms | 4.31 ms | 4.32 ms | median | 62 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 4.25 ms | 4.24 ms | 4.25 ms | median | 62 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 36.4 ms | 36.4 ms | 36.4 ms | median | 31 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = small, build = portable

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 36.4 ms | 36.4 ms | 36.4 ms | median | 31 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-each-set-fast"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = each, set = fast

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-module-threads8-messages-each-set-fast"></a>prove-time | 2.52 s | 2.48 s | 2.62 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 67.9 kB | 67.7 kB | 68 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-each-set-fast"></a>verify-time | 1.15 ms | 1.15 ms | 1.16 ms | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 982 ms | 951 ms | 999 ms | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-each-set-small"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = each, set = small

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-module-threads8-messages-each-set-small"></a>prove-time | 4.98 s | 4.92 s | 5.04 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-module-threads8-messages-each-set-small"></a>verify-bytes | 63.2 kB | 63 kB | 63.3 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-each-set-small"></a>verify-time | 1.13 ms | 1.13 ms | 1.13 ms | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 3.39 s | 3.39 s | 3.4 s | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-each"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = each

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t4032-n4032-f4031-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t4032-n4032-f4031-form-module-threads8-messages-each"></a>inner-bytes | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="peak-memory-t4032-n4032-f4031-form-module-threads8-messages-each"></a>peak-memory | 6.66 GB | 6.66 GB | 6.66 GB | mean | 1 |
| <a id="wall-check-inner-t4032-n4032-f4031-form-module-threads8-messages-each"></a>wall-check-inner | 11.9 ms | 11.8 ms | 11.9 ms | median | 3 |
| <a id="wall-prove-inner-t4032-n4032-f4031-form-module-threads8-messages-each"></a>wall-prove-inner | 1.59 s | 1.52 s | 1.64 s | median | 3 |
| <a id="wall-register-t4032-n4032-f4031-form-module-threads8-messages-each"></a>wall-register | 4.71 s | 4.64 s | 4.81 s | median | 3 |
| <a id="wall-setup-aggregator-t4032-n4032-f4031-form-module-threads8-messages-each"></a>wall-setup-aggregator | 6.37 s | 6.33 s | 6.41 s | median | 3 |
| <a id="wall-setup-prover-t4032-n4032-f4031-form-module-threads8-messages-each"></a>wall-setup-prover | 5.31 s | 5.26 s | 5.35 s | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-fast"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = fast

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast"></a>prove-time | 2.51 s | 2.47 s | 2.74 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 67.7 kB | 67.6 kB | 68 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast"></a>verify-time | 878 µs | 877 µs | 881 µs | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 985 ms | 962 ms | 1.13 s | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one-set-small"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one, set = small

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-small"></a>prove-time | 4.94 s | 4.92 s | 5.03 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-module-threads8-messages-one-set-small"></a>verify-bytes | 63.2 kB | 63.1 kB | 63.5 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-module-threads8-messages-one-set-small"></a>verify-time | 859 µs | 857 µs | 860 µs | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 3.44 s | 3.41 s | 3.45 s | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8-messages-one"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8, messages = one

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t4032-n4032-f4031-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t4032-n4032-f4031-form-module-threads8-messages-one"></a>inner-bytes | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="peak-memory-t4032-n4032-f4031-form-module-threads8-messages-one"></a>peak-memory | 6.61 GB | 6.61 GB | 6.61 GB | mean | 1 |
| <a id="wall-check-inner-t4032-n4032-f4031-form-module-threads8-messages-one"></a>wall-check-inner | 12.2 ms | 11.8 ms | 12.2 ms | median | 3 |
| <a id="wall-prove-inner-t4032-n4032-f4031-form-module-threads8-messages-one"></a>wall-prove-inner | 1.51 s | 1.49 s | 1.59 s | median | 3 |
| <a id="wall-register-t4032-n4032-f4031-form-module-threads8-messages-one"></a>wall-register | 4.72 s | 4.72 s | 4.79 s | median | 3 |
| <a id="wall-setup-aggregator-t4032-n4032-f4031-form-module-threads8-messages-one"></a>wall-setup-aggregator | 6.39 s | 6.37 s | 6.43 s | median | 3 |
| <a id="wall-setup-prover-t4032-n4032-f4031-form-module-threads8-messages-one"></a>wall-setup-prover | 5.36 s | 5.32 s | 5.37 s | median | 3 |

<a id="t4032-n4032-f4031-form-module-threads8"></a>

## t = 4032, n = 4032, f = 4031, form = module, threads = 8

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t4032-n4032-f4031-form-module-threads8"></a>load-time | 161 ms | 160 ms | 163 ms | median | 31 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-each-set-fast"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = each, set = fast

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-ring-threads8-messages-each-set-fast"></a>prove-time | 2.48 s | 2.43 s | 2.55 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 67.7 kB | 67.5 kB | 67.8 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-ring-threads8-messages-each-set-fast"></a>verify-time | 1.15 ms | 1.15 ms | 1.15 ms | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 957 ms | 956 ms | 960 ms | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-each-set-small"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = each, set = small

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-ring-threads8-messages-each-set-small"></a>prove-time | 4.88 s | 4.84 s | 5.01 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 62.9 kB | 62.8 kB | 63 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-ring-threads8-messages-each-set-small"></a>verify-time | 1.13 ms | 1.12 ms | 1.13 ms | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3.38 s | 3.37 s | 3.43 s | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-each"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = each

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>inner-bytes | 936 kB | 936 kB | 936 kB | mean | 1 |
| <a id="peak-memory-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>peak-memory | 6.15 GB | 6.15 GB | 6.15 GB | mean | 1 |
| <a id="wall-check-inner-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>wall-check-inner | 11.6 ms | 11.5 ms | 11.8 ms | median | 3 |
| <a id="wall-prove-inner-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>wall-prove-inner | 1.52 s | 1.46 s | 1.58 s | median | 3 |
| <a id="wall-register-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>wall-register | 4.52 s | 4.5 s | 4.59 s | median | 3 |
| <a id="wall-setup-aggregator-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 6.22 s | 6.19 s | 6.23 s | median | 3 |
| <a id="wall-setup-prover-t4032-n4032-f4031-form-ring-threads8-messages-each"></a>wall-setup-prover | 4.97 s | 4.97 s | 5.04 s | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-one-set-fast"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = one, set = fast

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-ring-threads8-messages-one-set-fast"></a>prove-time | 2.46 s | 2.41 s | 2.52 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 67.2 kB | 67.1 kB | 67.4 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-ring-threads8-messages-one-set-fast"></a>verify-time | 872 µs | 871 µs | 874 µs | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 942 ms | 940 ms | 944 ms | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-one-set-small"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = one, set = small

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t4032-n4032-f4031-form-ring-threads8-messages-one-set-small"></a>prove-time | 4.83 s | 4.8 s | 4.91 s | median | 3 |
| <a id="verify-bytes-t4032-n4032-f4031-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 62.7 kB | 62.5 kB | 62.9 kB | mean | 3 |
| <a id="verify-time-t4032-n4032-f4031-form-ring-threads8-messages-one-set-small"></a>verify-time | 849 µs | 847 µs | 850 µs | median | 248 |
| <a id="wall-aggregate-t4032-n4032-f4031-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 3.36 s | 3.33 s | 3.36 s | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8-messages-one"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8, messages = one

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>inner-bytes | 936 kB | 936 kB | 936 kB | mean | 1 |
| <a id="peak-memory-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>peak-memory | 6.29 GB | 6.29 GB | 6.29 GB | mean | 1 |
| <a id="wall-check-inner-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>wall-check-inner | 11.5 ms | 11.2 ms | 11.5 ms | median | 3 |
| <a id="wall-prove-inner-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>wall-prove-inner | 1.52 s | 1.46 s | 1.57 s | median | 3 |
| <a id="wall-register-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>wall-register | 4.5 s | 4.48 s | 4.54 s | median | 3 |
| <a id="wall-setup-aggregator-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 6.29 s | 6.23 s | 6.31 s | median | 3 |
| <a id="wall-setup-prover-t4032-n4032-f4031-form-ring-threads8-messages-one"></a>wall-setup-prover | 5 s | 4.98 s | 5.03 s | median | 3 |

<a id="t4032-n4032-f4031-form-ring-threads8"></a>

## t = 4032, n = 4032, f = 4031, form = ring, threads = 8

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t4032-n4032-f4031-form-ring-threads8"></a>load-time | 154 ms | 153 ms | 155 ms | median | 31 |

<a id="verifier-reference-n16128-t2689"></a>

## verifier = reference, n = 16128, t = 2689

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-verifier-reference-n16128-t2689"></a>verify-bytes | 63.4 kB | 63.4 kB | 63.4 kB | mean | 1 |
| <a id="verify-time-verifier-reference-n16128-t2689"></a>verify-time | 474 ms | 474 ms | 474 ms | median | 31 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-fast-build-clmul"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = fast, build = clmul

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast-build-clmul"></a>verify-time | 5.78 ms | 5.7 ms | 5.82 ms | median | 31 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-small-build-clmul"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = small, build = clmul

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-small-build-clmul"></a>verify-time | 5.62 ms | 5.6 ms | 5.63 ms | median | 31 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-fast-build-portable"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = fast, build = portable

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast-build-portable"></a>verify-time | 63.6 ms | 63.5 ms | 63.9 ms | median | 31 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-small-build-portable"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = small, build = portable

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-small-build-portable"></a>verify-time | 63.4 ms | 63.3 ms | 63.7 ms | median | 31 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-each-set-fast"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = each, set = fast

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-module-threads8-messages-each-set-fast"></a>prove-time | 3.02 s | 2.97 s | 3.1 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-module-threads8-messages-each-set-fast"></a>verify-bytes | 84.3 kB | 84.3 kB | 84.5 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-each-set-fast"></a>verify-time | 1.45 ms | 1.45 ms | 1.46 ms | median | 124 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-module-threads8-messages-each-set-fast"></a>wall-aggregate | 1.52 s | 1.47 s | 1.57 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-each-set-small"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = each, set = small

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-module-threads8-messages-each-set-small"></a>prove-time | 5.67 s | 5.48 s | 5.77 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-module-threads8-messages-each-set-small"></a>verify-bytes | 77.9 kB | 77.6 kB | 78.2 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-each-set-small"></a>verify-time | 1.44 ms | 1.44 ms | 1.45 ms | median | 124 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-module-threads8-messages-each-set-small"></a>wall-aggregate | 4.18 s | 3.94 s | 4.27 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-each"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = each

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t10923-n16128-f10922-form-module-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t10923-n16128-f10922-form-module-threads8-messages-each"></a>inner-bytes | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="peak-memory-t10923-n16128-f10922-form-module-threads8-messages-each"></a>peak-memory | 8.78 GB | 8.78 GB | 8.78 GB | mean | 1 |
| <a id="wall-check-inner-t10923-n16128-f10922-form-module-threads8-messages-each"></a>wall-check-inner | 11.7 ms | 11.6 ms | 11.7 ms | median | 3 |
| <a id="wall-prove-inner-t10923-n16128-f10922-form-module-threads8-messages-each"></a>wall-prove-inner | 1.46 s | 1.45 s | 1.49 s | median | 3 |
| <a id="wall-register-t10923-n16128-f10922-form-module-threads8-messages-each"></a>wall-register | 20.9 s | 19.9 s | 21 s | median | 3 |
| <a id="wall-setup-aggregator-t10923-n16128-f10922-form-module-threads8-messages-each"></a>wall-setup-aggregator | 6.74 s | 6.65 s | 6.75 s | median | 3 |
| <a id="wall-setup-prover-t10923-n16128-f10922-form-module-threads8-messages-each"></a>wall-setup-prover | 20.8 s | 20.8 s | 20.9 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-fast"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = fast

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast"></a>prove-time | 2.97 s | 2.91 s | 2.99 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast"></a>verify-bytes | 84.3 kB | 84.1 kB | 84.7 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast"></a>verify-time | 988 µs | 985 µs | 994 µs | median | 248 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-module-threads8-messages-one-set-fast"></a>wall-aggregate | 1.4 s | 1.38 s | 1.46 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one-set-small"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one, set = small

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-small"></a>prove-time | 5.4 s | 5.36 s | 5.7 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-module-threads8-messages-one-set-small"></a>verify-bytes | 77.8 kB | 77.6 kB | 78 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-module-threads8-messages-one-set-small"></a>verify-time | 977 µs | 972 µs | 982 µs | median | 248 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-module-threads8-messages-one-set-small"></a>wall-aggregate | 3.92 s | 3.88 s | 4.17 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8-messages-one"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8, messages = one

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t10923-n16128-f10922-form-module-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t10923-n16128-f10922-form-module-threads8-messages-one"></a>inner-bytes | 1 MB | 1 MB | 1 MB | mean | 1 |
| <a id="peak-memory-t10923-n16128-f10922-form-module-threads8-messages-one"></a>peak-memory | 8.94 GB | 8.94 GB | 8.94 GB | mean | 1 |
| <a id="wall-check-inner-t10923-n16128-f10922-form-module-threads8-messages-one"></a>wall-check-inner | 11.5 ms | 11.3 ms | 11.6 ms | median | 3 |
| <a id="wall-prove-inner-t10923-n16128-f10922-form-module-threads8-messages-one"></a>wall-prove-inner | 1.43 s | 1.43 s | 1.48 s | median | 3 |
| <a id="wall-register-t10923-n16128-f10922-form-module-threads8-messages-one"></a>wall-register | 19.7 s | 19.6 s | 20.6 s | median | 3 |
| <a id="wall-setup-aggregator-t10923-n16128-f10922-form-module-threads8-messages-one"></a>wall-setup-aggregator | 6.62 s | 6.6 s | 6.66 s | median | 3 |
| <a id="wall-setup-prover-t10923-n16128-f10922-form-module-threads8-messages-one"></a>wall-setup-prover | 21.4 s | 21.2 s | 21.4 s | median | 3 |

<a id="t10923-n16128-f10922-form-module-threads8"></a>

## t = 10923, n = 16128, f = 10922, form = module, threads = 8

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t10923-n16128-f10922-form-module-threads8"></a>load-time | 163 ms | 161 ms | 168 ms | median | 31 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-each-set-fast"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = each, set = fast

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-ring-threads8-messages-each-set-fast"></a>prove-time | 2.83 s | 2.82 s | 2.98 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-ring-threads8-messages-each-set-fast"></a>verify-bytes | 83.5 kB | 83.4 kB | 83.8 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-ring-threads8-messages-each-set-fast"></a>verify-time | 1.45 ms | 1.45 ms | 1.46 ms | median | 124 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-ring-threads8-messages-each-set-fast"></a>wall-aggregate | 1.33 s | 1.3 s | 1.49 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-each-set-small"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = each, set = small

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-ring-threads8-messages-each-set-small"></a>prove-time | 5.31 s | 5.25 s | 5.43 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-ring-threads8-messages-each-set-small"></a>verify-bytes | 77.2 kB | 76.8 kB | 77.6 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-ring-threads8-messages-each-set-small"></a>verify-time | 1.44 ms | 1.43 ms | 1.44 ms | median | 124 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-ring-threads8-messages-each-set-small"></a>wall-aggregate | 3.81 s | 3.77 s | 3.91 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-each"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = each

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>inner-bytes | 936 kB | 936 kB | 936 kB | mean | 1 |
| <a id="peak-memory-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>peak-memory | 8.4 GB | 8.4 GB | 8.4 GB | mean | 1 |
| <a id="wall-check-inner-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>wall-check-inner | 11.4 ms | 11.4 ms | 13.7 ms | median | 3 |
| <a id="wall-prove-inner-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>wall-prove-inner | 1.43 s | 1.43 s | 1.47 s | median | 3 |
| <a id="wall-register-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>wall-register | 18.8 s | 18.6 s | 19.2 s | median | 3 |
| <a id="wall-setup-aggregator-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>wall-setup-aggregator | 6.16 s | 6.08 s | 6.2 s | median | 3 |
| <a id="wall-setup-prover-t10923-n16128-f10922-form-ring-threads8-messages-each"></a>wall-setup-prover | 19.9 s | 19.8 s | 20.5 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-one-set-fast"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = one, set = fast

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-ring-threads8-messages-one-set-fast"></a>prove-time | 2.77 s | 2.74 s | 2.9 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-ring-threads8-messages-one-set-fast"></a>verify-bytes | 83.8 kB | 83.4 kB | 84 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-ring-threads8-messages-one-set-fast"></a>verify-time | 979 µs | 974 µs | 983 µs | median | 248 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-ring-threads8-messages-one-set-fast"></a>wall-aggregate | 1.3 s | 1.29 s | 1.4 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-one-set-small"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = one, set = small

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="prove-time-t10923-n16128-f10922-form-ring-threads8-messages-one-set-small"></a>prove-time | 5.15 s | 5.08 s | 5.41 s | median | 3 |
| <a id="verify-bytes-t10923-n16128-f10922-form-ring-threads8-messages-one-set-small"></a>verify-bytes | 77 kB | 76.7 kB | 77.2 kB | mean | 3 |
| <a id="verify-time-t10923-n16128-f10922-form-ring-threads8-messages-one-set-small"></a>verify-time | 965 µs | 962 µs | 968 µs | median | 248 |
| <a id="wall-aggregate-t10923-n16128-f10922-form-ring-threads8-messages-one-set-small"></a>wall-aggregate | 3.73 s | 3.6 s | 3.96 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8-messages-one"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8, messages = one

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="header-bytes-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>header-bytes | 120 B | 120 B | 120 B | mean | 1 |
| <a id="inner-bytes-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>inner-bytes | 936 kB | 936 kB | 936 kB | mean | 1 |
| <a id="peak-memory-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>peak-memory | 8.35 GB | 8.35 GB | 8.35 GB | mean | 1 |
| <a id="wall-check-inner-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>wall-check-inner | 10.8 ms | 10.8 ms | 11 ms | median | 3 |
| <a id="wall-prove-inner-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>wall-prove-inner | 1.43 s | 1.4 s | 1.46 s | median | 3 |
| <a id="wall-register-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>wall-register | 20.2 s | 19.4 s | 20.3 s | median | 3 |
| <a id="wall-setup-aggregator-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>wall-setup-aggregator | 6.25 s | 6.19 s | 6.29 s | median | 3 |
| <a id="wall-setup-prover-t10923-n16128-f10922-form-ring-threads8-messages-one"></a>wall-setup-prover | 20.2 s | 20.1 s | 20.5 s | median | 3 |

<a id="t10923-n16128-f10922-form-ring-threads8"></a>

## t = 10923, n = 16128, f = 10922, form = ring, threads = 8

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="load-time-t10923-n16128-f10922-form-ring-threads8"></a>load-time | 163 ms | 159 ms | 169 ms | median | 31 |
