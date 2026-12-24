# Measured costs: Varve keys

See the [page](../../ideas/seeds/varve-keys.md), [specification](../../specs/varve-keys.md), [varve-keys](../../code/varve-keys).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Costs of this design: *bytes-keygen*: the phase of keys, divided by the keys (in-bytes-keygen and cpu-party-keygen likewise); *bytes-offline*: what the tails add to the session of the seed, divided by the keys.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh varve-keys` | measured, 4 | `a6e9506ba856` |

<a id="t3-n4-f1-keys64"></a>

## t = 3, n = 4, f = 1, keys = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t3-n4-f1-keys64"></a>bytes-keygen | 48.7 kB | 48.7 kB | 48.7 kB | mean | 64 |
| <a id="bytes-offline-t3-n4-f1-keys64"></a>bytes-offline | 1.42 kB | 1.42 kB | 1.42 kB | mean | 64 |
| <a id="cpu-party-keygen-t3-n4-f1-keys64"></a>cpu-party-keygen | 1.66 ms | 1.66 ms | 1.66 ms | median | 64 |
| <a id="in-bytes-keygen-t3-n4-f1-keys64"></a>in-bytes-keygen | 72.4 kB | 72.4 kB | 72.4 kB | mean | 64 |
| <a id="rounds-keygen-t3-n4-f1-keys64"></a>rounds-keygen | 10 | 10 | 10 | mean | 1 |

<a id="t7-n10-f3-keys64"></a>

## t = 7, n = 10, f = 3, keys = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f3-keys64"></a>bytes-keygen | 56 kB | 56 kB | 56 kB | mean | 64 |
| <a id="bytes-offline-t7-n10-f3-keys64"></a>bytes-offline | 4.42 kB | 4.42 kB | 4.42 kB | mean | 64 |
| <a id="cpu-party-keygen-t7-n10-f3-keys64"></a>cpu-party-keygen | 2.02 ms | 2.02 ms | 2.02 ms | median | 64 |
| <a id="in-bytes-keygen-t7-n10-f3-keys64"></a>in-bytes-keygen | 95.4 kB | 95.4 kB | 95.4 kB | mean | 64 |
| <a id="rounds-keygen-t7-n10-f3-keys64"></a>rounds-keygen | 10 | 10 | 10 | mean | 1 |

<a id="t17-n25-f8-keys64"></a>

## t = 17, n = 25, f = 8, keys = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f8-keys64"></a>bytes-keygen | 59.9 kB | 59.9 kB | 59.9 kB | mean | 64 |
| <a id="bytes-offline-t17-n25-f8-keys64"></a>bytes-offline | 12.1 kB | 12.1 kB | 12.1 kB | mean | 64 |
| <a id="cpu-party-keygen-t17-n25-f8-keys64"></a>cpu-party-keygen | 2.6 ms | 2.6 ms | 2.6 ms | median | 64 |
| <a id="in-bytes-keygen-t17-n25-f8-keys64"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 64 |
| <a id="rounds-keygen-t17-n25-f8-keys64"></a>rounds-keygen | 10 | 10 | 10 | mean | 1 |

<a id="t25-n37-f12-keys32"></a>

## t = 25, n = 37, f = 12, keys = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t25-n37-f12-keys32"></a>bytes-keygen | 62.9 kB | 62.9 kB | 62.9 kB | mean | 32 |
| <a id="bytes-offline-t25-n37-f12-keys32"></a>bytes-offline | 18.2 kB | 18.2 kB | 18.2 kB | mean | 32 |
| <a id="cpu-party-keygen-t25-n37-f12-keys32"></a>cpu-party-keygen | 3.87 ms | 3.87 ms | 3.87 ms | median | 32 |
| <a id="in-bytes-keygen-t25-n37-f12-keys32"></a>in-bytes-keygen | 168 kB | 168 kB | 168 kB | mean | 32 |
| <a id="rounds-keygen-t25-n37-f12-keys32"></a>rounds-keygen | 10 | 10 | 10 | mean | 1 |

<a id="t67-n100-f33-keys8"></a>

## t = 67, n = 100, f = 33, keys = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t67-n100-f33-keys8"></a>bytes-keygen | 89.7 kB | 89.7 kB | 89.7 kB | mean | 8 |
| <a id="bytes-offline-t67-n100-f33-keys8"></a>bytes-offline | 50.8 kB | 50.8 kB | 50.8 kB | mean | 8 |
| <a id="cpu-party-keygen-t67-n100-f33-keys8"></a>cpu-party-keygen | 21.6 ms | 21.6 ms | 21.6 ms | median | 8 |
| <a id="in-bytes-keygen-t67-n100-f33-keys8"></a>in-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 8 |
| <a id="rounds-keygen-t67-n100-f33-keys8"></a>rounds-keygen | 10 | 10 | 10 | mean | 1 |
