# Measured costs: the engine of unaided Moulin

See the [page](../../ideas/test-hidden/preprocessing-engine.md), [specification](../../specs/moulin-unaided-engine.md), [moulin-mpc](../../code/moulin/mpc).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-mpc` | measured, 8 | `c5f43bdc8e40` |

<a id="t2-n3-f1"></a>

## t = 2, n = 3, f = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-session-t2-n3-f1"></a>bytes-session | 2.7 MB | 2.7 MB | 2.7 MB | mean | 1 |
| <a id="cpu-party-session-t2-n3-f1"></a>cpu-party-session | 850 ms | 850 ms | 850 ms | median | 1 |
| <a id="rounds-session-t2-n3-f1"></a>rounds-session | 10 | 10 | 10 | mean | 1 |

<a id="t3-n5-f2"></a>

## t = 3, n = 5, f = 2

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-session-t3-n5-f2"></a>bytes-session | 2.7 MB | 2.7 MB | 2.7 MB | mean | 1 |
| <a id="cpu-party-session-t3-n5-f2"></a>cpu-party-session | 872 ms | 872 ms | 872 ms | median | 1 |
| <a id="rounds-session-t3-n5-f2"></a>rounds-session | 10 | 10 | 10 | mean | 1 |

<a id="t7-n10-f6"></a>

## t = 7, n = 10, f = 6

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-session-t7-n10-f6"></a>bytes-session | 2.71 MB | 2.71 MB | 2.71 MB | mean | 1 |
| <a id="cpu-party-session-t7-n10-f6"></a>cpu-party-session | 909 ms | 909 ms | 909 ms | median | 1 |
| <a id="rounds-session-t7-n10-f6"></a>rounds-session | 10 | 10 | 10 | mean | 1 |

<a id="t17-n25-f16"></a>

## t = 17, n = 25, f = 16

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-session-t17-n25-f16"></a>bytes-session | 2.71 MB | 2.71 MB | 2.71 MB | mean | 1 |
| <a id="cpu-party-session-t17-n25-f16"></a>cpu-party-session | 1.16 s | 1.16 s | 1.16 s | median | 1 |
| <a id="rounds-session-t17-n25-f16"></a>rounds-session | 10 | 10 | 10 | mean | 1 |
