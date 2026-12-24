# Measured costs: Flat Moraine

See the [page](../../ideas/aggregate/aggregate.md), [specification](../../specs/moraine-flat.md), [aggregate-flat-verify](../../code/aggregate/flat-verify), [aggregate-flat-prove](../../code/aggregate/flat-prove).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh aggregate-flat-verify` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `94c93e294128` | `bbae308980b5` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh aggregate-flat-prove` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `86882f37687a` | `bbae308980b5` |

<a id="signers43-keys64-category1-form-no-digest-input-vector"></a>

## signers = 43, keys = 64, category = 1, form = no-digest, input = vector

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers43-keys64-category1-form-no-digest-input-vector"></a>verify-bytes | 70.7 kB | 70.7 kB | 70.7 kB | mean | 1 |
| <a id="verify-time-signers43-keys64-category1-form-no-digest-input-vector"></a>verify-time | 40 ms | 39.9 ms | 40.2 ms | median | 31 |

<a id="signers67-keys100-category1-form-no-digest-threads8"></a>

## signers = 67, keys = 100, category = 1, form = no-digest, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category1-form-no-digest-threads8"></a>peak-memory | 182 MB | 182 MB | 182 MB | mean | 1 |
| <a id="wall-signers67-keys100-category1-form-no-digest-threads8"></a>wall | 370 ms | 361 ms | 379 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category1-form-no-digest-threads8"></a>wall-setup | 6.93 ms | 6.93 ms | 6.93 ms | median | 1 |

<a id="signers67-keys100-category1-form-no-digest"></a>

## signers = 67, keys = 100, category = 1, form = no-digest

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category1-form-no-digest"></a>verify-bytes | 81 kB | 80.6 kB | 81.1 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category1-form-no-digest"></a>verify-time | 1.43 ms | 1.42 ms | 1.44 ms | median | 124 |

<a id="signers683-keys1024-category1-form-no-digest-threads8"></a>

## signers = 683, keys = 1024, category = 1, form = no-digest, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category1-form-no-digest-threads8"></a>peak-memory | 748 MB | 748 MB | 748 MB | mean | 1 |
| <a id="wall-signers683-keys1024-category1-form-no-digest-threads8"></a>wall | 1.83 s | 1.82 s | 1.92 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category1-form-no-digest-threads8"></a>wall-setup | 25.1 ms | 25.1 ms | 25.1 ms | median | 1 |

<a id="signers683-keys1024-category1-form-no-digest"></a>

## signers = 683, keys = 1024, category = 1, form = no-digest

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category1-form-no-digest"></a>verify-bytes | 101 kB | 101 kB | 102 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category1-form-no-digest"></a>verify-time | 4.31 ms | 4.28 ms | 4.34 ms | median | 62 |

<a id="signers17-keys25-category1-form-no-digest-threads8"></a>

## signers = 17, keys = 25, category = 1, form = no-digest, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category1-form-no-digest-threads8"></a>peak-memory | 85.8 MB | 85.8 MB | 85.8 MB | mean | 1 |
| <a id="wall-signers17-keys25-category1-form-no-digest-threads8"></a>wall | 210 ms | 202 ms | 242 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category1-form-no-digest-threads8"></a>wall-setup | 5.56 ms | 5.56 ms | 5.56 ms | median | 1 |

<a id="signers17-keys25-category1-form-no-digest"></a>

## signers = 17, keys = 25, category = 1, form = no-digest

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category1-form-no-digest"></a>verify-bytes | 63.7 kB | 62.4 kB | 64.3 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category1-form-no-digest"></a>verify-time | 1.05 ms | 1.05 ms | 1.06 ms | median | 248 |

<a id="signers171-keys256-category1-form-no-digest-threads8"></a>

## signers = 171, keys = 256, category = 1, form = no-digest, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category1-form-no-digest-threads8"></a>peak-memory | 285 MB | 285 MB | 285 MB | mean | 1 |
| <a id="wall-signers171-keys256-category1-form-no-digest-threads8"></a>wall | 450 ms | 445 ms | 460 ms | median | 5 |
| <a id="wall-setup-signers171-keys256-category1-form-no-digest-threads8"></a>wall-setup | 9.62 ms | 9.62 ms | 9.62 ms | median | 1 |

<a id="signers171-keys256-category1-form-no-digest"></a>

## signers = 171, keys = 256, category = 1, form = no-digest

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category1-form-no-digest"></a>verify-bytes | 88.9 kB | 88.1 kB | 89.4 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category1-form-no-digest"></a>verify-time | 2.19 ms | 2.13 ms | 2.19 ms | median | 124 |

<a id="signers67-keys100-category1-form-no-digest-small-threads8"></a>

## signers = 67, keys = 100, category = 1, form = no-digest-small, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category1-form-no-digest-small-threads8"></a>peak-memory | 181 MB | 181 MB | 181 MB | mean | 1 |
| <a id="wall-signers67-keys100-category1-form-no-digest-small-threads8"></a>wall | 832 ms | 823 ms | 926 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category1-form-no-digest-small-threads8"></a>wall-setup | 6.93 ms | 6.93 ms | 6.93 ms | median | 1 |

<a id="signers67-keys100-category1-form-no-digest-small"></a>

## signers = 67, keys = 100, category = 1, form = no-digest-small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category1-form-no-digest-small"></a>verify-bytes | 75.6 kB | 75.4 kB | 76 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category1-form-no-digest-small"></a>verify-time | 1.4 ms | 1.39 ms | 1.41 ms | median | 124 |

<a id="signers683-keys1024-category1-form-no-digest-small-threads8"></a>

## signers = 683, keys = 1024, category = 1, form = no-digest-small, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category1-form-no-digest-small-threads8"></a>peak-memory | 979 MB | 979 MB | 979 MB | mean | 1 |
| <a id="wall-signers683-keys1024-category1-form-no-digest-small-threads8"></a>wall | 3.61 s | 3.58 s | 3.72 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category1-form-no-digest-small-threads8"></a>wall-setup | 25.3 ms | 25.3 ms | 25.3 ms | median | 1 |

<a id="signers683-keys1024-category1-form-no-digest-small"></a>

## signers = 683, keys = 1024, category = 1, form = no-digest-small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category1-form-no-digest-small"></a>verify-bytes | 93.6 kB | 93.1 kB | 94 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category1-form-no-digest-small"></a>verify-time | 5.9 ms | 5.75 ms | 6.09 ms | median | 31 |

<a id="signers17-keys25-category1-form-no-digest-small-threads8"></a>

## signers = 17, keys = 25, category = 1, form = no-digest-small, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category1-form-no-digest-small-threads8"></a>peak-memory | 81.3 MB | 81.3 MB | 81.3 MB | mean | 1 |
| <a id="wall-signers17-keys25-category1-form-no-digest-small-threads8"></a>wall | 501 ms | 498 ms | 516 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category1-form-no-digest-small-threads8"></a>wall-setup | 5.43 ms | 5.43 ms | 5.43 ms | median | 1 |

<a id="signers17-keys25-category1-form-no-digest-small"></a>

## signers = 17, keys = 25, category = 1, form = no-digest-small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category1-form-no-digest-small"></a>verify-bytes | 59.5 kB | 59.2 kB | 59.9 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category1-form-no-digest-small"></a>verify-time | 1.03 ms | 1.03 ms | 1.04 ms | median | 248 |

<a id="signers171-keys256-category1-form-no-digest-small-threads8"></a>

## signers = 171, keys = 256, category = 1, form = no-digest-small, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category1-form-no-digest-small-threads8"></a>peak-memory | 287 MB | 287 MB | 287 MB | mean | 1 |
| <a id="wall-signers171-keys256-category1-form-no-digest-small-threads8"></a>wall | 972 ms | 957 ms | 1.01 s | median | 5 |
| <a id="wall-setup-signers171-keys256-category1-form-no-digest-small-threads8"></a>wall-setup | 9.47 ms | 9.47 ms | 9.47 ms | median | 1 |

<a id="signers171-keys256-category1-form-no-digest-small"></a>

## signers = 171, keys = 256, category = 1, form = no-digest-small

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category1-form-no-digest-small"></a>verify-bytes | 81.9 kB | 81.6 kB | 82.4 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category1-form-no-digest-small"></a>verify-time | 2.12 ms | 2.08 ms | 2.16 ms | median | 124 |
