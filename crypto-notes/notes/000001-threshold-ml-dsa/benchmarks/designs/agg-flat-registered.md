# Measured costs: flat Moraine on registered keys

See the [page](../../ideas/aggregate/aggregate.md), [specification](../../specs/moraine-flat-registered.md), [aggregate-flat-verify-registered](../../code/aggregate/flat-verify-registered), [aggregate-flat-prove-registered](../../code/aggregate/flat-prove-registered), [aggregate-flat-prove-203](../../code/aggregate/flat-prove-203).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs.

| Run | Command | How, on cores | Flags | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh aggregate-flat-verify-registered` | measured, 4 | `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `09d9d0d60494` | `bbae308980b5` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh aggregate-flat-prove-registered` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `f1bf0d656c00` | `bbae308980b5` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh aggregate-flat-prove-203` | measured, 8 | `-Ctarget-cpu=native -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false` | `6e9bd046eb25` | `bbae308980b5` |

<a id="signers43-keys64-category1-form-registered-input-vector"></a>

## signers = 43, keys = 64, category = 1, form = registered, input = vector

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers43-keys64-category1-form-registered-input-vector"></a>verify-bytes | 159 kB | 159 kB | 159 kB | mean | 1 |
| <a id="verify-time-signers43-keys64-category1-form-registered-input-vector"></a>verify-time | 18.2 ms | 18.2 ms | 18.3 ms | median | 31 |

<a id="signers67-keys100-category1-form-registered-threads8"></a>

## signers = 67, keys = 100, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category1-form-registered-threads8"></a>peak-memory | 445 MB | 445 MB | 445 MB | mean | 1 |
| <a id="wall-signers67-keys100-category1-form-registered-threads8"></a>wall | 389 ms | 364 ms | 394 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category1-form-registered-threads8"></a>wall-setup | 1.37 s | 1.37 s | 1.37 s | median | 1 |

<a id="signers67-keys100-category1-form-registered"></a>

## signers = 67, keys = 100, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category1-form-registered"></a>verify-bytes | 177 kB | 176 kB | 177 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category1-form-registered"></a>verify-time | 1.64 ms | 1.63 ms | 1.65 ms | median | 124 |

<a id="signers683-keys1024-category1-form-registered-threads8"></a>

## signers = 683, keys = 1024, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category1-form-registered-threads8"></a>peak-memory | 1.42 GB | 1.42 GB | 1.42 GB | mean | 1 |
| <a id="wall-signers683-keys1024-category1-form-registered-threads8"></a>wall | 1.88 s | 1.84 s | 1.92 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category1-form-registered-threads8"></a>wall-setup | 1.96 s | 1.96 s | 1.96 s | median | 1 |

<a id="signers683-keys1024-category1-form-registered"></a>

## signers = 683, keys = 1024, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category1-form-registered"></a>verify-bytes | 212 kB | 211 kB | 212 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category1-form-registered"></a>verify-time | 1.89 ms | 1.88 ms | 1.89 ms | median | 124 |

<a id="signers10923-keys16128-category1-form-registered-threads8"></a>

## signers = 10923, keys = 16128, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers10923-keys16128-category1-form-registered-threads8"></a>peak-memory | 14.4 GB | 14.4 GB | 14.4 GB | mean | 1 |
| <a id="wall-signers10923-keys16128-category1-form-registered-threads8"></a>wall | 18.8 s | 18.3 s | 18.9 s | median | 5 |
| <a id="wall-setup-signers10923-keys16128-category1-form-registered-threads8"></a>wall-setup | 50.1 s | 50.1 s | 50.1 s | median | 1 |

<a id="signers10923-keys16128-category1-form-registered"></a>

## signers = 10923, keys = 16128, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers10923-keys16128-category1-form-registered"></a>verify-bytes | 365 kB | 364 kB | 365 kB | mean | 5 |
| <a id="verify-time-signers10923-keys16128-category1-form-registered"></a>verify-time | 3.35 ms | 3.34 ms | 3.37 ms | median | 62 |

<a id="signers17-keys25-category1-form-registered-threads8"></a>

## signers = 17, keys = 25, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category1-form-registered-threads8"></a>peak-memory | 223 MB | 223 MB | 223 MB | mean | 1 |
| <a id="wall-signers17-keys25-category1-form-registered-threads8"></a>wall | 170 ms | 162 ms | 181 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category1-form-registered-threads8"></a>wall-setup | 1.19 s | 1.19 s | 1.19 s | median | 1 |

<a id="signers17-keys25-category1-form-registered"></a>

## signers = 17, keys = 25, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category1-form-registered"></a>verify-bytes | 152 kB | 151 kB | 152 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category1-form-registered"></a>verify-time | 1.39 ms | 1.39 ms | 1.4 ms | median | 124 |

<a id="signers171-keys256-category1-form-registered-threads8"></a>

## signers = 171, keys = 256, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category1-form-registered-threads8"></a>peak-memory | 537 MB | 537 MB | 537 MB | mean | 1 |
| <a id="wall-signers171-keys256-category1-form-registered-threads8"></a>wall | 460 ms | 439 ms | 471 ms | median | 5 |
| <a id="wall-setup-signers171-keys256-category1-form-registered-threads8"></a>wall-setup | 1.33 s | 1.33 s | 1.33 s | median | 1 |

<a id="signers171-keys256-category1-form-registered"></a>

## signers = 171, keys = 256, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category1-form-registered"></a>verify-bytes | 185 kB | 185 kB | 186 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category1-form-registered"></a>verify-time | 1.61 ms | 1.61 ms | 1.61 ms | median | 124 |

<a id="signers4032-keys4032-category1-form-registered-threads8"></a>

## signers = 4032, keys = 4032, category = 1, form = registered, threads = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers4032-keys4032-category1-form-registered-threads8"></a>peak-memory | 4.57 GB | 4.57 GB | 4.57 GB | mean | 1 |
| <a id="wall-signers4032-keys4032-category1-form-registered-threads8"></a>wall | 6.51 s | 6.32 s | 6.59 s | median | 5 |
| <a id="wall-setup-signers4032-keys4032-category1-form-registered-threads8"></a>wall-setup | 4.52 s | 4.52 s | 4.52 s | median | 1 |

<a id="signers4032-keys4032-category1-form-registered"></a>

## signers = 4032, keys = 4032, category = 1, form = registered

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers4032-keys4032-category1-form-registered"></a>verify-bytes | 263 kB | 263 kB | 263 kB | mean | 5 |
| <a id="verify-time-signers4032-keys4032-category1-form-registered"></a>verify-time | 2.76 ms | 2.72 ms | 2.8 ms | median | 62 |

<a id="signers67-keys100-category3-form-registered-threads8"></a>

## signers = 67, keys = 100, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers67-keys100-category3-form-registered-threads8"></a>peak-memory | 563 MB | 563 MB | 563 MB | mean | 1 |
| <a id="wall-signers67-keys100-category3-form-registered-threads8"></a>wall | 334 ms | 333 ms | 336 ms | median | 5 |
| <a id="wall-setup-signers67-keys100-category3-form-registered-threads8"></a>wall-setup | 1.4 s | 1.4 s | 1.4 s | median | 1 |

<a id="signers67-keys100-category3-form-registered"></a>

## signers = 67, keys = 100, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers67-keys100-category3-form-registered"></a>verify-bytes | 299 kB | 299 kB | 301 kB | mean | 5 |
| <a id="verify-time-signers67-keys100-category3-form-registered"></a>verify-time | 1.84 ms | 1.83 ms | 1.84 ms | median | 124 |

<a id="signers683-keys1024-category3-form-registered-threads8"></a>

## signers = 683, keys = 1024, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers683-keys1024-category3-form-registered-threads8"></a>peak-memory | 1.66 GB | 1.66 GB | 1.66 GB | mean | 1 |
| <a id="wall-signers683-keys1024-category3-form-registered-threads8"></a>wall | 1.99 s | 1.93 s | 2 s | median | 5 |
| <a id="wall-setup-signers683-keys1024-category3-form-registered-threads8"></a>wall-setup | 1.97 s | 1.97 s | 1.97 s | median | 1 |

<a id="signers683-keys1024-category3-form-registered"></a>

## signers = 683, keys = 1024, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers683-keys1024-category3-form-registered"></a>verify-bytes | 356 kB | 355 kB | 357 kB | mean | 5 |
| <a id="verify-time-signers683-keys1024-category3-form-registered"></a>verify-time | 2.13 ms | 2.12 ms | 2.14 ms | median | 124 |

<a id="signers10923-keys16128-category3-form-registered-threads8"></a>

## signers = 10923, keys = 16128, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers10923-keys16128-category3-form-registered-threads8"></a>peak-memory | 14.9 GB | 14.9 GB | 14.9 GB | mean | 1 |
| <a id="wall-signers10923-keys16128-category3-form-registered-threads8"></a>wall | 15.1 s | 14.9 s | 15.1 s | median | 5 |
| <a id="wall-setup-signers10923-keys16128-category3-form-registered-threads8"></a>wall-setup | 49.4 s | 49.4 s | 49.4 s | median | 1 |

<a id="signers10923-keys16128-category3-form-registered"></a>

## signers = 10923, keys = 16128, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers10923-keys16128-category3-form-registered"></a>verify-bytes | 590 kB | 589 kB | 591 kB | mean | 5 |
| <a id="verify-time-signers10923-keys16128-category3-form-registered"></a>verify-time | 3.8 ms | 3.79 ms | 3.81 ms | median | 62 |

<a id="signers17-keys25-category3-form-registered-threads8"></a>

## signers = 17, keys = 25, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers17-keys25-category3-form-registered-threads8"></a>peak-memory | 256 MB | 256 MB | 256 MB | mean | 1 |
| <a id="wall-signers17-keys25-category3-form-registered-threads8"></a>wall | 157 ms | 157 ms | 161 ms | median | 5 |
| <a id="wall-setup-signers17-keys25-category3-form-registered-threads8"></a>wall-setup | 1.21 s | 1.21 s | 1.21 s | median | 1 |

<a id="signers17-keys25-category3-form-registered"></a>

## signers = 17, keys = 25, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers17-keys25-category3-form-registered"></a>verify-bytes | 246 kB | 246 kB | 247 kB | mean | 5 |
| <a id="verify-time-signers17-keys25-category3-form-registered"></a>verify-time | 1.64 ms | 1.63 ms | 1.65 ms | median | 124 |

<a id="signers171-keys256-category3-form-registered-threads8"></a>

## signers = 171, keys = 256, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers171-keys256-category3-form-registered-threads8"></a>peak-memory | 649 MB | 649 MB | 649 MB | mean | 1 |
| <a id="wall-signers171-keys256-category3-form-registered-threads8"></a>wall | 400 ms | 398 ms | 403 ms | median | 5 |
| <a id="wall-setup-signers171-keys256-category3-form-registered-threads8"></a>wall-setup | 1.35 s | 1.35 s | 1.35 s | median | 1 |

<a id="signers171-keys256-category3-form-registered"></a>

## signers = 171, keys = 256, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers171-keys256-category3-form-registered"></a>verify-bytes | 313 kB | 311 kB | 313 kB | mean | 5 |
| <a id="verify-time-signers171-keys256-category3-form-registered"></a>verify-time | 2.02 ms | 2 ms | 2.06 ms | median | 124 |

<a id="signers4032-keys4032-category3-form-registered-threads8"></a>

## signers = 4032, keys = 4032, category = 3, form = registered, threads = 8

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="peak-memory-signers4032-keys4032-category3-form-registered-threads8"></a>peak-memory | 5.42 GB | 5.42 GB | 5.42 GB | mean | 1 |
| <a id="wall-signers4032-keys4032-category3-form-registered-threads8"></a>wall | 5.31 s | 5.24 s | 5.47 s | median | 5 |
| <a id="wall-setup-signers4032-keys4032-category3-form-registered-threads8"></a>wall-setup | 4.57 s | 4.57 s | 4.57 s | median | 1 |

<a id="signers4032-keys4032-category3-form-registered"></a>

## signers = 4032, keys = 4032, category = 3, form = registered

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-signers4032-keys4032-category3-form-registered"></a>verify-bytes | 453 kB | 452 kB | 454 kB | mean | 5 |
| <a id="verify-time-signers4032-keys4032-category3-form-registered"></a>verify-time | 2.72 ms | 2.71 ms | 2.74 ms | median | 62 |
