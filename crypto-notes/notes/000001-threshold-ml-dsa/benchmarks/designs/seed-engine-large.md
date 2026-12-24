# Measured costs: the engine for large groups

See the [page](../../ideas/across/large-groups.md), [specification](../../specs/large-engine.md), [large-engine](../../code/large-engine).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh large-engine` | measured, 8 | `d9cd2b9c9fd4` |

<a id="t5-n7-f2-slots2-rows4194304"></a>

## t = 5, n = 7, f = 2, slots = 2, rows = 4194304

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n7-f2-slots2-rows4194304"></a>bytes-batch | 936 kB | 936 kB | 936 kB | mean | 3 |
| <a id="cpu-coordinator-batch-t5-n7-f2-slots2-rows4194304"></a>cpu-coordinator-batch | 30.9 ms | 30.7 ms | 30.9 ms | median | 3 |
| <a id="cpu-party-batch-t5-n7-f2-slots2-rows4194304"></a>cpu-party-batch | 65.1 ms | 64.6 ms | 65.2 ms | median | 3 |
| <a id="in-bytes-batch-t5-n7-f2-slots2-rows4194304"></a>in-bytes-batch | 418 kB | 418 kB | 418 kB | mean | 3 |
| <a id="rounds-batch-t5-n7-f2-slots2-rows4194304"></a>rounds-batch | 30 | 30 | 30 | mean | 3 |
| <a id="wall-batch-t5-n7-f2-slots2-rows4194304"></a>wall-batch | 97.7 ms | 96.8 ms | 98.3 ms | median | 3 |

<a id="t17-n25-f8-slots5-rows4194240"></a>

## t = 17, n = 25, f = 8, slots = 5, rows = 4194240

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t17-n25-f8-slots5-rows4194240"></a>bytes-batch | 424 kB | 424 kB | 424 kB | mean | 3 |
| <a id="cpu-coordinator-batch-t17-n25-f8-slots5-rows4194240"></a>cpu-coordinator-batch | 69.3 ms | 69.3 ms | 69.6 ms | median | 3 |
| <a id="cpu-party-batch-t17-n25-f8-slots5-rows4194240"></a>cpu-party-batch | 29.3 ms | 28.8 ms | 29.3 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f8-slots5-rows4194240"></a>in-bytes-batch | 169 kB | 169 kB | 169 kB | mean | 3 |
| <a id="rounds-batch-t17-n25-f8-slots5-rows4194240"></a>rounds-batch | 29 | 29 | 29 | mean | 3 |
| <a id="wall-batch-t17-n25-f8-slots5-rows4194240"></a>wall-batch | 99.8 ms | 99.3 ms | 101 ms | median | 3 |

<a id="t34-n50-f16-slots9-rows4193856"></a>

## t = 34, n = 50, f = 16, slots = 9, rows = 4193856

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t34-n50-f16-slots9-rows4193856"></a>bytes-batch | 251 kB | 251 kB | 251 kB | mean | 3 |
| <a id="cpu-coordinator-batch-t34-n50-f16-slots9-rows4193856"></a>cpu-coordinator-batch | 112 ms | 111 ms | 113 ms | median | 3 |
| <a id="cpu-party-batch-t34-n50-f16-slots9-rows4193856"></a>cpu-party-batch | 22.3 ms | 21.7 ms | 25 ms | median | 3 |
| <a id="in-bytes-batch-t34-n50-f16-slots9-rows4193856"></a>in-bytes-batch | 101 kB | 101 kB | 101 kB | mean | 3 |
| <a id="rounds-batch-t34-n50-f16-slots9-rows4193856"></a>rounds-batch | 29 | 29 | 29 | mean | 3 |
| <a id="wall-batch-t34-n50-f16-slots9-rows4193856"></a>wall-batch | 135 ms | 134 ms | 140 ms | median | 3 |

<a id="t67-n100-f33-slots17-rows4194240"></a>

## t = 67, n = 100, f = 33, slots = 17, rows = 4194240

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t67-n100-f33-slots17-rows4194240"></a>bytes-batch | 149 kB | 149 kB | 149 kB | mean | 3 |
| <a id="cpu-coordinator-batch-t67-n100-f33-slots17-rows4194240"></a>cpu-coordinator-batch | 255 ms | 253 ms | 261 ms | median | 3 |
| <a id="cpu-party-batch-t67-n100-f33-slots17-rows4194240"></a>cpu-party-batch | 25.9 ms | 25.8 ms | 26.2 ms | median | 3 |
| <a id="in-bytes-batch-t67-n100-f33-slots17-rows4194240"></a>in-bytes-batch | 66.7 kB | 66.7 kB | 66.7 kB | mean | 3 |
| <a id="rounds-batch-t67-n100-f33-slots17-rows4194240"></a>rounds-batch | 29 | 29 | 29 | mean | 3 |
| <a id="wall-batch-t67-n100-f33-slots17-rows4194240"></a>wall-batch | 282 ms | 280 ms | 288 ms | median | 3 |
