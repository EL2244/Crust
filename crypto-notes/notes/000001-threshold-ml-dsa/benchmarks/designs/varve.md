# Measured costs: Varve

See the [page](../../ideas/seeds/varve.md), [specification](../../specs/varve.md), [varve](../../code/varve).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Costs of this design: *row-bytes*: the table's row for one view; *verify-bytes-table*: what an outside verifier fetches for one view (head, row and path); *verify-time-vote*: the check of one vote's field; *bytes-offline*: the session's bytes, divided by the views.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh varve` | measured, 8 | `0b4b582e1a3e` |

<a id="t3-n4-f1-views16384-late0"></a>

## t = 3, n = 4, f = 1, views = 16384, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-views16384-late0"></a>bytes-offline | 523 B | 523 B | 523 B | mean | 49152 |
| <a id="bytes-online-t3-n4-f1-views16384-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-views16384-late0"></a>cpu-coordinator-offline | 5.04 µs | 4.87 µs | 5.25 µs | median | 49152 |
| <a id="cpu-party-offline-t3-n4-f1-views16384-late0"></a>cpu-party-offline | 16.4 µs | 16.4 µs | 16.6 µs | median | 49152 |
| <a id="cpu-party-online-t3-n4-f1-views16384-late0"></a>cpu-party-online | 3.04 µs | 3.03 µs | 3.05 µs | median | 63488 |
| <a id="in-bytes-offline-t3-n4-f1-views16384-late0"></a>in-bytes-offline | 766 B | 766 B | 766 B | mean | 49152 |
| <a id="rounds-offline-t3-n4-f1-views16384-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t3-n4-f1-views16384-late0"></a>row-bytes | 158 B | 158 B | 158 B | mean | 1 |
| <a id="store-t3-n4-f1-views16384-late0"></a>store | 158 B | 158 B | 158 B | mean | 16384 |
| <a id="verify-bytes-t3-n4-f1-views16384-late0"></a>verify-bytes | 96 B | 96 B | 96 B | mean | 1 |
| <a id="verify-bytes-table-t3-n4-f1-views16384-late0"></a>verify-bytes-table | 1.38 kB | 1.38 kB | 1.38 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-views16384-late0"></a>verify-time | 5.93 µs | 5.92 µs | 5.96 µs | median | 31744 |
| <a id="verify-time-vote-t3-n4-f1-views16384-late0"></a>verify-time-vote | 0.911 µs | 0.908 µs | 0.914 µs | median | 253952 |
| <a id="wall-offline-t3-n4-f1-views16384-late0"></a>wall-offline | 21.7 µs | 21.4 µs | 22.1 µs | median | 49152 |

<a id="t3-n4-f1-views16384-late1"></a>

## t = 3, n = 4, f = 1, views = 16384, late = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-views16384-late1"></a>bytes-offline | 350 B | 350 B | 350 B | mean | 49152 |
| <a id="bytes-online-t3-n4-f1-views16384-late1"></a>bytes-online | 80 B | 80 B | 80 B | mean | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-views16384-late1"></a>cpu-coordinator-offline | 1.84 µs | 1.73 µs | 1.9 µs | median | 49152 |
| <a id="cpu-party-offline-t3-n4-f1-views16384-late1"></a>cpu-party-offline | 15.9 µs | 15.8 µs | 15.9 µs | median | 49152 |
| <a id="cpu-party-online-t3-n4-f1-views16384-late1"></a>cpu-party-online | 6.18 µs | 6.17 µs | 6.19 µs | median | 31744 |
| <a id="in-bytes-offline-t3-n4-f1-views16384-late1"></a>in-bytes-offline | 639 B | 639 B | 639 B | mean | 49152 |
| <a id="rounds-offline-t3-n4-f1-views16384-late1"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t3-n4-f1-views16384-late1"></a>row-bytes | 284 B | 284 B | 284 B | mean | 1 |
| <a id="store-t3-n4-f1-views16384-late1"></a>store | 284 B | 284 B | 284 B | mean | 16384 |
| <a id="verify-bytes-t3-n4-f1-views16384-late1"></a>verify-bytes | 144 B | 144 B | 144 B | mean | 1 |
| <a id="verify-bytes-table-t3-n4-f1-views16384-late1"></a>verify-bytes-table | 1.5 kB | 1.5 kB | 1.5 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-views16384-late1"></a>verify-time | 7.28 µs | 7.27 µs | 7.29 µs | median | 31744 |
| <a id="verify-time-vote-t3-n4-f1-views16384-late1"></a>verify-time-vote | 2.22 µs | 2.22 µs | 2.22 µs | median | 126976 |
| <a id="wall-offline-t3-n4-f1-views16384-late1"></a>wall-offline | 17.9 µs | 17.7 µs | 17.9 µs | median | 49152 |

<a id="t5-n7-f2-views16384-late0"></a>

## t = 5, n = 7, f = 2, views = 16384, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t5-n7-f2-views16384-late0"></a>bytes-offline | 1.01 kB | 1.01 kB | 1.01 kB | mean | 49152 |
| <a id="bytes-online-t5-n7-f2-views16384-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t5-n7-f2-views16384-late0"></a>cpu-coordinator-offline | 19 µs | 19 µs | 19 µs | median | 49152 |
| <a id="cpu-party-offline-t5-n7-f2-views16384-late0"></a>cpu-party-offline | 27.7 µs | 27.6 µs | 27.9 µs | median | 49152 |
| <a id="cpu-party-online-t5-n7-f2-views16384-late0"></a>cpu-party-online | 3.02 µs | 3.02 µs | 3.02 µs | median | 63488 |
| <a id="in-bytes-offline-t5-n7-f2-views16384-late0"></a>in-bytes-offline | 1.59 kB | 1.59 kB | 1.59 kB | mean | 49152 |
| <a id="rounds-offline-t5-n7-f2-views16384-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t5-n7-f2-views16384-late0"></a>row-bytes | 284 B | 284 B | 284 B | mean | 1 |
| <a id="store-t5-n7-f2-views16384-late0"></a>store | 284 B | 284 B | 284 B | mean | 16384 |
| <a id="verify-bytes-t5-n7-f2-views16384-late0"></a>verify-bytes | 160 B | 160 B | 160 B | mean | 1 |
| <a id="verify-bytes-table-t5-n7-f2-views16384-late0"></a>verify-bytes-table | 1.5 kB | 1.5 kB | 1.5 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-views16384-late0"></a>verify-time | 7.91 µs | 7.91 µs | 7.92 µs | median | 31744 |
| <a id="verify-time-vote-t5-n7-f2-views16384-late0"></a>verify-time-vote | 0.908 µs | 0.907 µs | 0.909 µs | median | 253952 |
| <a id="wall-offline-t5-n7-f2-views16384-late0"></a>wall-offline | 47.4 µs | 47.2 µs | 47.5 µs | median | 49152 |

<a id="t5-n7-f2-views16384-late2"></a>

## t = 5, n = 7, f = 2, views = 16384, late = 2

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t5-n7-f2-views16384-late2"></a>bytes-offline | 633 B | 633 B | 633 B | mean | 49152 |
| <a id="bytes-online-t5-n7-f2-views16384-late2"></a>bytes-online | 112 B | 112 B | 112 B | mean | 1 |
| <a id="cpu-coordinator-offline-t5-n7-f2-views16384-late2"></a>cpu-coordinator-offline | 8.7 µs | 8.66 µs | 8.74 µs | median | 49152 |
| <a id="cpu-party-offline-t5-n7-f2-views16384-late2"></a>cpu-party-offline | 32.8 µs | 31 µs | 33.1 µs | median | 49152 |
| <a id="cpu-party-online-t5-n7-f2-views16384-late2"></a>cpu-party-online | 8.4 µs | 8.39 µs | 8.41 µs | median | 31744 |
| <a id="in-bytes-offline-t5-n7-f2-views16384-late2"></a>in-bytes-offline | 1.61 kB | 1.61 kB | 1.61 kB | mean | 49152 |
| <a id="rounds-offline-t5-n7-f2-views16384-late2"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t5-n7-f2-views16384-late2"></a>row-bytes | 788 B | 788 B | 788 B | mean | 1 |
| <a id="store-t5-n7-f2-views16384-late2"></a>store | 789 B | 789 B | 789 B | mean | 16384 |
| <a id="verify-bytes-t5-n7-f2-views16384-late2"></a>verify-bytes | 320 B | 320 B | 320 B | mean | 1 |
| <a id="verify-bytes-table-t5-n7-f2-views16384-late2"></a>verify-bytes-table | 2 kB | 2 kB | 2 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-views16384-late2"></a>verify-time | 12.6 µs | 12.6 µs | 12.7 µs | median | 15872 |
| <a id="verify-time-vote-t5-n7-f2-views16384-late2"></a>verify-time-vote | 3.19 µs | 3.19 µs | 3.2 µs | median | 63488 |
| <a id="wall-offline-t5-n7-f2-views16384-late2"></a>wall-offline | 42.3 µs | 40.3 µs | 42.5 µs | median | 49152 |

<a id="t7-n10-f3-views16384-late0"></a>

## t = 7, n = 10, f = 3, views = 16384, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-views16384-late0"></a>bytes-offline | 1.51 kB | 1.51 kB | 1.51 kB | mean | 49152 |
| <a id="bytes-online-t7-n10-f3-views16384-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-views16384-late0"></a>cpu-coordinator-offline | 41.8 µs | 41.5 µs | 41.9 µs | median | 49152 |
| <a id="cpu-party-offline-t7-n10-f3-views16384-late0"></a>cpu-party-offline | 38.7 µs | 38.6 µs | 39.7 µs | median | 49152 |
| <a id="cpu-party-online-t7-n10-f3-views16384-late0"></a>cpu-party-online | 3.04 µs | 3.04 µs | 3.04 µs | median | 63488 |
| <a id="in-bytes-offline-t7-n10-f3-views16384-late0"></a>in-bytes-offline | 2.45 kB | 2.45 kB | 2.45 kB | mean | 49152 |
| <a id="rounds-offline-t7-n10-f3-views16384-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t7-n10-f3-views16384-late0"></a>row-bytes | 410 B | 410 B | 410 B | mean | 1 |
| <a id="store-t7-n10-f3-views16384-late0"></a>store | 410 B | 410 B | 410 B | mean | 16384 |
| <a id="verify-bytes-t7-n10-f3-views16384-late0"></a>verify-bytes | 224 B | 224 B | 224 B | mean | 1 |
| <a id="verify-bytes-table-t7-n10-f3-views16384-late0"></a>verify-bytes-table | 1.63 kB | 1.63 kB | 1.63 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-views16384-late0"></a>verify-time | 9.9 µs | 9.89 µs | 9.91 µs | median | 15872 |
| <a id="verify-time-vote-t7-n10-f3-views16384-late0"></a>verify-time-vote | 0.887 µs | 0.886 µs | 0.888 µs | median | 253952 |
| <a id="wall-offline-t7-n10-f3-views16384-late0"></a>wall-offline | 81.7 µs | 81.1 µs | 83.3 µs | median | 49152 |

<a id="t7-n10-f3-views16384-late3"></a>

## t = 7, n = 10, f = 3, views = 16384, late = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-views16384-late3"></a>bytes-offline | 917 B | 917 B | 917 B | mean | 49152 |
| <a id="bytes-online-t7-n10-f3-views16384-late3"></a>bytes-online | 144 B | 144 B | 144 B | mean | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-views16384-late3"></a>cpu-coordinator-offline | 16 µs | 15.9 µs | 17.3 µs | median | 49152 |
| <a id="cpu-party-offline-t7-n10-f3-views16384-late3"></a>cpu-party-offline | 44.2 µs | 44 µs | 44.5 µs | median | 49152 |
| <a id="cpu-party-online-t7-n10-f3-views16384-late3"></a>cpu-party-online | 10.6 µs | 10.6 µs | 10.6 µs | median | 15872 |
| <a id="in-bytes-offline-t7-n10-f3-views16384-late3"></a>in-bytes-offline | 2.97 kB | 2.97 kB | 2.97 kB | mean | 49152 |
| <a id="rounds-offline-t7-n10-f3-views16384-late3"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t7-n10-f3-views16384-late3"></a>row-bytes | 1.54 kB | 1.54 kB | 1.54 kB | mean | 1 |
| <a id="store-t7-n10-f3-views16384-late3"></a>store | 1.55 kB | 1.55 kB | 1.55 kB | mean | 16384 |
| <a id="verify-bytes-t7-n10-f3-views16384-late3"></a>verify-bytes | 560 B | 560 B | 560 B | mean | 1 |
| <a id="verify-bytes-table-t7-n10-f3-views16384-late3"></a>verify-bytes-table | 2.76 kB | 2.76 kB | 2.76 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-views16384-late3"></a>verify-time | 20.1 µs | 20 µs | 20.1 µs | median | 7936 |
| <a id="verify-time-vote-t7-n10-f3-views16384-late3"></a>verify-time-vote | 4.19 µs | 4.19 µs | 4.2 µs | median | 63488 |
| <a id="wall-offline-t7-n10-f3-views16384-late3"></a>wall-offline | 60.4 µs | 60.3 µs | 62.5 µs | median | 49152 |

<a id="t17-n25-f8-views16384-late0"></a>

## t = 17, n = 25, f = 8, views = 16384, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-views16384-late0"></a>bytes-offline | 4.02 kB | 4.02 kB | 4.02 kB | mean | 49152 |
| <a id="bytes-online-t17-n25-f8-views16384-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-views16384-late0"></a>cpu-coordinator-offline | 311 µs | 310 µs | 312 µs | median | 49152 |
| <a id="cpu-party-offline-t17-n25-f8-views16384-late0"></a>cpu-party-offline | 102 µs | 101 µs | 103 µs | median | 49152 |
| <a id="cpu-party-online-t17-n25-f8-views16384-late0"></a>cpu-party-online | 3.07 µs | 3.06 µs | 3.07 µs | median | 63488 |
| <a id="in-bytes-offline-t17-n25-f8-views16384-late0"></a>in-bytes-offline | 6.85 kB | 6.85 kB | 6.85 kB | mean | 49152 |
| <a id="rounds-offline-t17-n25-f8-views16384-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t17-n25-f8-views16384-late0"></a>row-bytes | 1.04 kB | 1.04 kB | 1.04 kB | mean | 1 |
| <a id="store-t17-n25-f8-views16384-late0"></a>store | 1.04 kB | 1.04 kB | 1.04 kB | mean | 16384 |
| <a id="verify-bytes-t17-n25-f8-views16384-late0"></a>verify-bytes | 544 B | 544 B | 544 B | mean | 1 |
| <a id="verify-bytes-table-t17-n25-f8-views16384-late0"></a>verify-bytes-table | 2.26 kB | 2.26 kB | 2.26 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-views16384-late0"></a>verify-time | 20.9 µs | 20.9 µs | 20.9 µs | median | 7936 |
| <a id="verify-time-vote-t17-n25-f8-views16384-late0"></a>verify-time-vote | 0.912 µs | 0.911 µs | 0.913 µs | median | 253952 |
| <a id="wall-offline-t17-n25-f8-views16384-late0"></a>wall-offline | 420 µs | 417 µs | 420 µs | median | 49152 |

<a id="t17-n25-f8-views8192-late8"></a>

## t = 17, n = 25, f = 8, views = 8192, late = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-views8192-late8"></a>bytes-offline | 2.34 kB | 2.34 kB | 2.34 kB | mean | 24576 |
| <a id="bytes-online-t17-n25-f8-views8192-late8"></a>bytes-online | 304 B | 304 B | 304 B | mean | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-views8192-late8"></a>cpu-coordinator-offline | 225 µs | 215 µs | 226 µs | median | 24576 |
| <a id="cpu-party-offline-t17-n25-f8-views8192-late8"></a>cpu-party-offline | 186 µs | 185 µs | 190 µs | median | 24576 |
| <a id="cpu-party-online-t17-n25-f8-views8192-late8"></a>cpu-party-online | 21.6 µs | 21.6 µs | 21.7 µs | median | 7936 |
| <a id="in-bytes-offline-t17-n25-f8-views8192-late8"></a>in-bytes-offline | 15.5 kB | 15.5 kB | 15.5 kB | mean | 24576 |
| <a id="rounds-offline-t17-n25-f8-views8192-late8"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t17-n25-f8-views8192-late8"></a>row-bytes | 9.1 kB | 9.1 kB | 9.1 kB | mean | 1 |
| <a id="store-t17-n25-f8-views8192-late8"></a>store | 9.13 kB | 9.13 kB | 9.13 kB | mean | 8192 |
| <a id="verify-bytes-t17-n25-f8-views8192-late8"></a>verify-bytes | 2.72 kB | 2.72 kB | 2.72 kB | mean | 1 |
| <a id="verify-bytes-table-t17-n25-f8-views8192-late8"></a>verify-bytes-table | 10.3 kB | 10.3 kB | 10.3 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-views8192-late8"></a>verify-time | 91.1 µs | 91.1 µs | 91.2 µs | median | 1984 |
| <a id="verify-time-vote-t17-n25-f8-views8192-late8"></a>verify-time-vote | 9.63 µs | 9.62 µs | 9.64 µs | median | 31744 |
| <a id="wall-offline-t17-n25-f8-views8192-late8"></a>wall-offline | 414 µs | 404 µs | 421 µs | median | 24576 |

<a id="t25-n37-f12-views8192-late0"></a>

## t = 25, n = 37, f = 12, views = 8192, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-views8192-late0"></a>bytes-offline | 6.04 kB | 6.04 kB | 6.04 kB | mean | 24576 |
| <a id="bytes-online-t25-n37-f12-views8192-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t25-n37-f12-views8192-late0"></a>cpu-coordinator-offline | 721 µs | 710 µs | 723 µs | median | 24576 |
| <a id="cpu-party-offline-t25-n37-f12-views8192-late0"></a>cpu-party-offline | 155 µs | 155 µs | 155 µs | median | 24576 |
| <a id="cpu-party-online-t25-n37-f12-views8192-late0"></a>cpu-party-online | 3.09 µs | 3.09 µs | 3.1 µs | median | 63488 |
| <a id="in-bytes-offline-t25-n37-f12-views8192-late0"></a>in-bytes-offline | 10.5 kB | 10.5 kB | 10.5 kB | mean | 24576 |
| <a id="rounds-offline-t25-n37-f12-views8192-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t25-n37-f12-views8192-late0"></a>row-bytes | 1.54 kB | 1.54 kB | 1.54 kB | mean | 1 |
| <a id="store-t25-n37-f12-views8192-late0"></a>store | 1.54 kB | 1.54 kB | 1.54 kB | mean | 8192 |
| <a id="verify-bytes-t25-n37-f12-views8192-late0"></a>verify-bytes | 800 B | 800 B | 800 B | mean | 1 |
| <a id="verify-bytes-table-t25-n37-f12-views8192-late0"></a>verify-bytes-table | 2.71 kB | 2.71 kB | 2.71 kB | mean | 1 |
| <a id="verify-time-t25-n37-f12-views8192-late0"></a>verify-time | 30.4 µs | 30.3 µs | 30.4 µs | median | 7936 |
| <a id="verify-time-vote-t25-n37-f12-views8192-late0"></a>verify-time-vote | 0.913 µs | 0.912 µs | 0.914 µs | median | 253952 |
| <a id="wall-offline-t25-n37-f12-views8192-late0"></a>wall-offline | 880 µs | 870 µs | 881 µs | median | 24576 |

<a id="t25-n37-f12-views2048-late12"></a>

## t = 25, n = 37, f = 12, views = 2048, late = 12

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-views2048-late12"></a>bytes-offline | 3.52 kB | 3.52 kB | 3.52 kB | mean | 6144 |
| <a id="bytes-online-t25-n37-f12-views2048-late12"></a>bytes-online | 432 B | 432 B | 432 B | mean | 1 |
| <a id="cpu-coordinator-offline-t25-n37-f12-views2048-late12"></a>cpu-coordinator-offline | 481 µs | 468 µs | 488 µs | median | 6144 |
| <a id="cpu-party-offline-t25-n37-f12-views2048-late12"></a>cpu-party-offline | 367 µs | 364 µs | 380 µs | median | 6144 |
| <a id="cpu-party-online-t25-n37-f12-views2048-late12"></a>cpu-party-online | 30.4 µs | 30.4 µs | 30.5 µs | median | 7936 |
| <a id="in-bytes-offline-t25-n37-f12-views2048-late12"></a>in-bytes-offline | 33 kB | 33 kB | 33 kB | mean | 6144 |
| <a id="rounds-offline-t25-n37-f12-views2048-late12"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t25-n37-f12-views2048-late12"></a>row-bytes | 19.7 kB | 19.7 kB | 19.7 kB | mean | 1 |
| <a id="store-t25-n37-f12-views2048-late12"></a>store | 19.9 kB | 19.9 kB | 19.9 kB | mean | 2048 |
| <a id="verify-bytes-t25-n37-f12-views2048-late12"></a>verify-bytes | 5.6 kB | 5.6 kB | 5.6 kB | mean | 1 |
| <a id="verify-bytes-table-t25-n37-f12-views2048-late12"></a>verify-bytes-table | 20.8 kB | 20.8 kB | 20.8 kB | mean | 1 |
| <a id="verify-time-t25-n37-f12-views2048-late12"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="verify-time-vote-t25-n37-f12-views2048-late12"></a>verify-time-vote | 14 µs | 14 µs | 14 µs | median | 15872 |
| <a id="wall-offline-t25-n37-f12-views2048-late12"></a>wall-offline | 858 µs | 857 µs | 866 µs | median | 6144 |

<a id="t67-n100-f33-views2048-late0"></a>

## t = 67, n = 100, f = 33, views = 2048, late = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-views2048-late0"></a>bytes-offline | 16.7 kB | 16.7 kB | 16.7 kB | mean | 6144 |
| <a id="bytes-online-t67-n100-f33-views2048-late0"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-views2048-late0"></a>cpu-coordinator-offline | 5.3 ms | 5.29 ms | 5.3 ms | median | 6144 |
| <a id="cpu-party-offline-t67-n100-f33-views2048-late0"></a>cpu-party-offline | 546 µs | 540 µs | 546 µs | median | 6144 |
| <a id="cpu-party-online-t67-n100-f33-views2048-late0"></a>cpu-party-online | 3.18 µs | 3.17 µs | 3.18 µs | median | 63488 |
| <a id="in-bytes-offline-t67-n100-f33-views2048-late0"></a>in-bytes-offline | 31.6 kB | 31.6 kB | 31.6 kB | mean | 6144 |
| <a id="rounds-offline-t67-n100-f33-views2048-late0"></a>rounds-offline | 8 | 8 | 8 | mean | 1 |
| <a id="row-bytes-t67-n100-f33-views2048-late0"></a>row-bytes | 4.19 kB | 4.19 kB | 4.19 kB | mean | 1 |
| <a id="store-t67-n100-f33-views2048-late0"></a>store | 4.19 kB | 4.19 kB | 4.19 kB | mean | 2048 |
| <a id="verify-bytes-t67-n100-f33-views2048-late0"></a>verify-bytes | 2.14 kB | 2.14 kB | 2.14 kB | mean | 1 |
| <a id="verify-bytes-table-t67-n100-f33-views2048-late0"></a>verify-bytes-table | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-views2048-late0"></a>verify-time | 93.4 µs | 93.2 µs | 93.4 µs | median | 1984 |
| <a id="verify-time-vote-t67-n100-f33-views2048-late0"></a>verify-time-vote | 0.918 µs | 0.916 µs | 0.919 µs | median | 253952 |
| <a id="wall-offline-t67-n100-f33-views2048-late0"></a>wall-offline | 5.85 ms | 5.84 ms | 5.86 ms | median | 6144 |

<a id="t67-n100-f33-views128-late33"></a>

## t = 67, n = 100, f = 33, views = 128, late = 33

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-views128-late33"></a>bytes-offline | 11.2 kB | 11.2 kB | 11.2 kB | mean | 384 |
| <a id="bytes-online-t67-n100-f33-views128-late33"></a>bytes-online | 1.1 kB | 1.1 kB | 1.1 kB | mean | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-views128-late33"></a>cpu-coordinator-offline | 11.3 ms | 11.1 ms | 11.6 ms | median | 384 |
| <a id="cpu-party-offline-t67-n100-f33-views128-late33"></a>cpu-party-offline | 3.27 ms | 3.25 ms | 3.35 ms | median | 384 |
| <a id="cpu-party-online-t67-n100-f33-views128-late33"></a>cpu-party-online | 76.7 µs | 76.6 µs | 76.7 µs | median | 3968 |
| <a id="in-bytes-offline-t67-n100-f33-views128-late33"></a>in-bytes-offline | 278 kB | 278 kB | 278 kB | mean | 384 |
| <a id="rounds-offline-t67-n100-f33-views128-late33"></a>rounds-offline | 9 | 9 | 9 | mean | 1 |
| <a id="row-bytes-t67-n100-f33-views128-late33"></a>row-bytes | 141 kB | 141 kB | 141 kB | mean | 1 |
| <a id="store-t67-n100-f33-views128-late33"></a>store | 168 kB | 168 kB | 168 kB | mean | 128 |
| <a id="verify-bytes-t67-n100-f33-views128-late33"></a>verify-bytes | 37.5 kB | 37.5 kB | 37.5 kB | mean | 1 |
| <a id="verify-bytes-table-t67-n100-f33-views128-late33"></a>verify-bytes-table | 142 kB | 142 kB | 142 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-views128-late33"></a>verify-time | 1.51 ms | 1.51 ms | 1.52 ms | median | 124 |
| <a id="verify-time-vote-t67-n100-f33-views128-late33"></a>verify-time-vote | 40.2 µs | 40.1 µs | 40.3 µs | median | 3968 |
| <a id="wall-offline-t67-n100-f33-views128-late33"></a>wall-offline | 14.8 ms | 14.6 ms | 15.1 ms | median | 384 |
