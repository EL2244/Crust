# Measured costs: flat Moraine with a digest

See the [page](../../ideas/aggregate/aggregate.md), [specification](../../specs/moraine-flat.md), [aggregate-flat-prove](../../code/aggregate/flat-prove), [aggregate-flat-verify-203](../../code/aggregate/flat-verify-203), [aggregate-flat-prove-203](../../code/aggregate/flat-prove-203).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh aggregate-flat-prove` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `86882f37687a` | `bbae308980b5` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh aggregate-flat-verify-203` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `774dba75359e` | `bbae308980b5` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh aggregate-flat-prove-203` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `6e9bd046eb25` | `bbae308980b5` |

<a id="signers67-keys100-category1-form-digest-threads8"></a>

## signers = 67, keys = 100, category = 1, form = digest, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category1-form-digest-threads8"></a>peak-memory | 188 MB | 188 MB | 188 MB | mean | 1 |
| <a id="wall-signers67-keys100-category1-form-digest-threads8"></a>wall | 388 ms | 388 ms | 394 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category1-form-digest-threads8"></a>wall-setup | 6.97 ms | 6.97 ms | 6.97 ms | median | 1 |

<a id="signers67-keys100-category1-form-digest"></a>

## signers = 67, keys = 100, category = 1, form = digest

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category1-form-digest"></a>verify-bytes | 102 kB | 101 kB | 102 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category1-form-digest"></a>verify-time | 2.38 ms | 2.36 ms | 2.4 ms | median | 124 |

<a id="signers683-keys1024-category1-form-digest-threads8"></a>

## signers = 683, keys = 1024, category = 1, form = digest, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category1-form-digest-threads8"></a>peak-memory | 815 MB | 815 MB | 815 MB | mean | 1 |
| <a id="wall-signers683-keys1024-category1-form-digest-threads8"></a>wall | 1.88 s | 1.82 s | 2.19 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category1-form-digest-threads8"></a>wall-setup | 25.3 ms | 25.3 ms | 25.3 ms | median | 1 |

<a id="signers683-keys1024-category1-form-digest"></a>

## signers = 683, keys = 1024, category = 1, form = digest

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category1-form-digest"></a>verify-bytes | 123 kB | 122 kB | 124 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category1-form-digest"></a>verify-time | 8.08 ms | 8 ms | 8.39 ms | median | 31 |

<a id="signers17-keys25-category1-form-digest-threads8"></a>

## signers = 17, keys = 25, category = 1, form = digest, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category1-form-digest-threads8"></a>peak-memory | 96.4 MB | 96.4 MB | 96.4 MB | mean | 1 |
| <a id="wall-signers17-keys25-category1-form-digest-threads8"></a>wall | 228 ms | 222 ms | 241 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category1-form-digest-threads8"></a>wall-setup | 5.42 ms | 5.42 ms | 5.42 ms | median | 1 |

<a id="signers17-keys25-category1-form-digest"></a>

## signers = 17, keys = 25, category = 1, form = digest

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category1-form-digest"></a>verify-bytes | 84.7 kB | 84.1 kB | 85.3 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category1-form-digest"></a>verify-time | 1.82 ms | 1.81 ms | 1.82 ms | median | 124 |

<a id="signers171-keys256-category1-form-digest-threads8"></a>

## signers = 171, keys = 256, category = 1, form = digest, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category1-form-digest-threads8"></a>peak-memory | 293 MB | 293 MB | 293 MB | mean | 1 |
| <a id="wall-signers171-keys256-category1-form-digest-threads8"></a>wall | 467 ms | 467 ms | 481 ms | median | 5 |
| <a id="wall-setup-signers171-keys256-category1-form-digest-threads8"></a>wall-setup | 9.91 ms | 9.91 ms | 9.91 ms | median | 1 |

<a id="signers171-keys256-category1-form-digest"></a>

## signers = 171, keys = 256, category = 1, form = digest

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category1-form-digest"></a>verify-bytes | 109 kB | 108 kB | 109 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category1-form-digest"></a>verify-time | 3.74 ms | 3.72 ms | 3.76 ms | median | 62 |

<a id="signers67-keys100-category1-form-digest-small-threads8"></a>

## signers = 67, keys = 100, category = 1, form = digest-small, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category1-form-digest-small-threads8"></a>peak-memory | 196 MB | 196 MB | 196 MB | mean | 1 |
| <a id="wall-signers67-keys100-category1-form-digest-small-threads8"></a>wall | 873 ms | 846 ms | 877 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category1-form-digest-small-threads8"></a>wall-setup | 6.88 ms | 6.88 ms | 6.88 ms | median | 1 |

<a id="signers67-keys100-category1-form-digest-small"></a>

## signers = 67, keys = 100, category = 1, form = digest-small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category1-form-digest-small"></a>verify-bytes | 96.1 kB | 95.4 kB | 96.8 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category1-form-digest-small"></a>verify-time | 2.31 ms | 2.28 ms | 2.35 ms | median | 124 |

<a id="signers683-keys1024-category1-form-digest-small-threads8"></a>

## signers = 683, keys = 1024, category = 1, form = digest-small, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category1-form-digest-small-threads8"></a>peak-memory | 835 MB | 835 MB | 835 MB | mean | 1 |
| <a id="wall-signers683-keys1024-category1-form-digest-small-threads8"></a>wall | 3.75 s | 3.64 s | 3.77 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category1-form-digest-small-threads8"></a>wall-setup | 25.5 ms | 25.5 ms | 25.5 ms | median | 1 |

<a id="signers683-keys1024-category1-form-digest-small"></a>

## signers = 683, keys = 1024, category = 1, form = digest-small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category1-form-digest-small"></a>verify-bytes | 118 kB | 118 kB | 119 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category1-form-digest-small"></a>verify-time | 7.97 ms | 7.95 ms | 8.02 ms | median | 31 |

<a id="signers17-keys25-category1-form-digest-small-threads8"></a>

## signers = 17, keys = 25, category = 1, form = digest-small, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category1-form-digest-small-threads8"></a>peak-memory | 99 MB | 99 MB | 99 MB | mean | 1 |
| <a id="wall-signers17-keys25-category1-form-digest-small-threads8"></a>wall | 471 ms | 463 ms | 481 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category1-form-digest-small-threads8"></a>wall-setup | 5.46 ms | 5.46 ms | 5.46 ms | median | 1 |

<a id="signers17-keys25-category1-form-digest-small"></a>

## signers = 17, keys = 25, category = 1, form = digest-small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category1-form-digest-small"></a>verify-bytes | 79.6 kB | 78.9 kB | 80.1 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category1-form-digest-small"></a>verify-time | 1.76 ms | 1.75 ms | 1.76 ms | median | 124 |

<a id="signers171-keys256-category1-form-digest-small-threads8"></a>

## signers = 171, keys = 256, category = 1, form = digest-small, threads = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category1-form-digest-small-threads8"></a>peak-memory | 317 MB | 317 MB | 317 MB | mean | 1 |
| <a id="wall-signers171-keys256-category1-form-digest-small-threads8"></a>wall | 1.09 s | 1.01 s | 1.1 s | median | 5 |
| <a id="wall-setup-signers171-keys256-category1-form-digest-small-threads8"></a>wall-setup | 9.62 ms | 9.62 ms | 9.62 ms | median | 1 |

<a id="signers171-keys256-category1-form-digest-small"></a>

## signers = 171, keys = 256, category = 1, form = digest-small

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category1-form-digest-small"></a>verify-bytes | 102 kB | 102 kB | 102 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category1-form-digest-small"></a>verify-time | 3.76 ms | 3.69 ms | 3.96 ms | median | 62 |

<a id="signers43-keys64-category3-form-whole-input-vector"></a>

## signers = 43, keys = 64, category = 3, form = whole, input = vector

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers43-keys64-category3-form-whole-input-vector"></a>verify-bytes | 161 kB | 161 kB | 161 kB | mean | 1 |
| <a id="verify-time-signers43-keys64-category3-form-whole-input-vector"></a>verify-time | 89.6 ms | 89.5 ms | 89.7 ms | median | 31 |

<a id="signers67-keys100-category3-form-whole-threads8"></a>

## signers = 67, keys = 100, category = 3, form = whole, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category3-form-whole-threads8"></a>peak-memory | 332 MB | 332 MB | 332 MB | mean | 1 |
| <a id="wall-signers67-keys100-category3-form-whole-threads8"></a>wall | 297 ms | 295 ms | 307 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category3-form-whole-threads8"></a>wall-setup | 6.81 ms | 6.81 ms | 6.81 ms | median | 1 |

<a id="signers67-keys100-category3-form-whole"></a>

## signers = 67, keys = 100, category = 3, form = whole

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category3-form-whole"></a>verify-bytes | 191 kB | 190 kB | 191 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category3-form-whole"></a>verify-time | 2.77 ms | 2.76 ms | 2.8 ms | median | 62 |

<a id="signers683-keys1024-category3-form-whole-threads8"></a>

## signers = 683, keys = 1024, category = 3, form = whole, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category3-form-whole-threads8"></a>peak-memory | 927 MB | 927 MB | 927 MB | mean | 1 |
| <a id="wall-signers683-keys1024-category3-form-whole-threads8"></a>wall | 2.03 s | 1.98 s | 2.1 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category3-form-whole-threads8"></a>wall-setup | 24.6 ms | 24.6 ms | 24.6 ms | median | 1 |

<a id="signers683-keys1024-category3-form-whole"></a>

## signers = 683, keys = 1024, category = 3, form = whole

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category3-form-whole"></a>verify-bytes | 232 kB | 232 kB | 233 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category3-form-whole"></a>verify-time | 10.3 ms | 10.2 ms | 10.4 ms | median | 31 |

<a id="signers17-keys25-category3-form-whole-threads8"></a>

## signers = 17, keys = 25, category = 3, form = whole, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category3-form-whole-threads8"></a>peak-memory | 214 MB | 214 MB | 214 MB | mean | 1 |
| <a id="wall-signers17-keys25-category3-form-whole-threads8"></a>wall | 132 ms | 132 ms | 149 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category3-form-whole-threads8"></a>wall-setup | 5.46 ms | 5.46 ms | 5.46 ms | median | 1 |

<a id="signers17-keys25-category3-form-whole"></a>

## signers = 17, keys = 25, category = 3, form = whole

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category3-form-whole"></a>verify-bytes | 151 kB | 150 kB | 152 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category3-form-whole"></a>verify-time | 2.06 ms | 2.06 ms | 2.07 ms | median | 124 |

<a id="signers171-keys256-category3-form-whole-threads8"></a>

## signers = 171, keys = 256, category = 3, form = whole, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category3-form-whole-threads8"></a>peak-memory | 372 MB | 372 MB | 372 MB | mean | 1 |
| <a id="wall-signers171-keys256-category3-form-whole-threads8"></a>wall | 445 ms | 436 ms | 451 ms | median | 5 |
| <a id="wall-setup-signers171-keys256-category3-form-whole-threads8"></a>wall-setup | 9.37 ms | 9.37 ms | 9.37 ms | median | 1 |

<a id="signers171-keys256-category3-form-whole"></a>

## signers = 171, keys = 256, category = 3, form = whole

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category3-form-whole"></a>verify-bytes | 201 kB | 201 kB | 201 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category3-form-whole"></a>verify-time | 4.77 ms | 4.75 ms | 4.82 ms | median | 31 |
