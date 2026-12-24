# Measured costs: the engine on seeds

See the [page](../../ideas/across/seed-engine.md), [specification](../../specs/seed-engine.md), [seed-engine](../../code/seed-engine).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh seed-engine` | measured, 8 | `29e763d6d448` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh seed-engine streams=keccak` | measured, 8 | `29e763d6d448` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh seed-engine features=whitened streams=whitened` | measured, 8 | `ba7e3c2040cb` |

<a id="t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>

## t = 2, n = 3, f = 1, streams = aes, batch = gates, rows = 1048576

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>cpu-coordinator-batch | 708 µs | 694 µs | 715 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>cpu-party-batch | 8.55 ms | 8.44 ms | 8.6 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>in-bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-aes-batch-gates-rows1048576"></a>wall-batch | 9.52 ms | 9.45 ms | 9.61 ms | median | 5 |

<a id="t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>

## t = 2, n = 3, f = 1, streams = keccak, batch = gates, rows = 1048576

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>cpu-coordinator-batch | 709 µs | 704 µs | 736 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>cpu-party-batch | 9.58 ms | 9.39 ms | 9.87 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>in-bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-keccak-batch-gates-rows1048576"></a>wall-batch | 10.7 ms | 10.5 ms | 11.1 ms | median | 5 |

<a id="t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>

## t = 2, n = 3, f = 1, streams = whitened, batch = gates, rows = 1048576

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>cpu-coordinator-batch | 706 µs | 694 µs | 749 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>cpu-party-batch | 8.42 ms | 8.38 ms | 8.43 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>in-bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-whitened-batch-gates-rows1048576"></a>wall-batch | 9.32 ms | 9.3 ms | 9.39 ms | median | 5 |

<a id="t2-n3-f1-streams-aes-batch-ties-rows360448"></a>

## t = 2, n = 3, f = 1, streams = aes, batch = ties, rows = 360448

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>cpu-coordinator-batch | 653 µs | 646 µs | 660 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>cpu-party-batch | 58.3 ms | 57.4 ms | 62 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>in-bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-aes-batch-ties-rows360448"></a>wall-batch | 61.8 ms | 60.8 ms | 65.5 ms | median | 5 |

<a id="t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>

## t = 2, n = 3, f = 1, streams = keccak, batch = ties, rows = 360448

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>cpu-coordinator-batch | 674 µs | 670 µs | 691 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>cpu-party-batch | 65.7 ms | 65.4 ms | 66.2 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>in-bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-keccak-batch-ties-rows360448"></a>wall-batch | 68.7 ms | 66.3 ms | 69.7 ms | median | 5 |

<a id="t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>

## t = 2, n = 3, f = 1, streams = whitened, batch = ties, rows = 360448

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>cpu-coordinator-batch | 634 µs | 622 µs | 640 µs | median | 5 |
| <a id="cpu-party-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>cpu-party-batch | 62.5 ms | 62.3 ms | 63.5 ms | median | 5 |
| <a id="in-bytes-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>in-bytes-batch | 156 kB | 156 kB | 156 kB | mean | 5 |
| <a id="rounds-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t2-n3-f1-streams-whitened-batch-ties-rows360448"></a>wall-batch | 65.9 ms | 65.5 ms | 66.9 ms | median | 5 |

<a id="t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>

## t = 3, n = 5, f = 2, streams = aes, batch = gates, rows = 1048576

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>cpu-coordinator-batch | 840 µs | 821 µs | 856 µs | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>cpu-party-batch | 10.1 ms | 10.1 ms | 10.2 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-aes-batch-gates-rows1048576"></a>wall-batch | 11.2 ms | 11.1 ms | 11.3 ms | median | 5 |

<a id="t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>

## t = 3, n = 5, f = 2, streams = keccak, batch = gates, rows = 1048576

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>cpu-coordinator-batch | 872 µs | 867 µs | 880 µs | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>cpu-party-batch | 12.4 ms | 12.2 ms | 13 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-keccak-batch-gates-rows1048576"></a>wall-batch | 13.7 ms | 13.7 ms | 14.1 ms | median | 5 |

<a id="t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>

## t = 3, n = 5, f = 2, streams = whitened, batch = gates, rows = 1048576

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>bytes-batch | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>cpu-coordinator-batch | 815 µs | 810 µs | 821 µs | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>cpu-party-batch | 9.94 ms | 9.94 ms | 10.1 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-whitened-batch-gates-rows1048576"></a>wall-batch | 11 ms | 11 ms | 11.1 ms | median | 5 |

<a id="t3-n5-f2-streams-aes-batch-ties-rows524288"></a>

## t = 3, n = 5, f = 2, streams = aes, batch = ties, rows = 524288

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>bytes-batch | 173 kB | 173 kB | 173 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>cpu-coordinator-batch | 1.14 ms | 1.1 ms | 1.2 ms | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>cpu-party-batch | 72.6 ms | 72 ms | 72.6 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>in-bytes-batch | 285 kB | 285 kB | 285 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-aes-batch-ties-rows524288"></a>wall-batch | 76.8 ms | 76.6 ms | 77.9 ms | median | 5 |

<a id="t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>

## t = 3, n = 5, f = 2, streams = keccak, batch = ties, rows = 524288

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>bytes-batch | 173 kB | 173 kB | 173 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>cpu-coordinator-batch | 1.19 ms | 1.15 ms | 1.26 ms | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>cpu-party-batch | 75.9 ms | 75.6 ms | 76.9 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>in-bytes-batch | 285 kB | 285 kB | 285 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-keccak-batch-ties-rows524288"></a>wall-batch | 80.7 ms | 79.2 ms | 80.9 ms | median | 5 |

<a id="t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>

## t = 3, n = 5, f = 2, streams = whitened, batch = ties, rows = 524288

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>bytes-batch | 173 kB | 173 kB | 173 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>cpu-coordinator-batch | 1.17 ms | 1.12 ms | 1.23 ms | median | 5 |
| <a id="cpu-party-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>cpu-party-batch | 71.1 ms | 70.9 ms | 71.6 ms | median | 5 |
| <a id="in-bytes-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>in-bytes-batch | 285 kB | 285 kB | 285 kB | mean | 5 |
| <a id="rounds-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t3-n5-f2-streams-whitened-batch-ties-rows524288"></a>wall-batch | 75.7 ms | 74.7 ms | 76.6 ms | median | 5 |

<a id="t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>

## t = 5, n = 9, f = 4, streams = aes, batch = gates, rows = 1048576

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.12 ms | 1.12 ms | 1.14 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>cpu-party-batch | 12.8 ms | 12.6 ms | 13 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-aes-batch-gates-rows1048576"></a>wall-batch | 14.5 ms | 14.2 ms | 14.6 ms | median | 5 |

<a id="t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>

## t = 5, n = 9, f = 4, streams = keccak, batch = gates, rows = 1048576

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.21 ms | 1.19 ms | 1.23 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>cpu-party-batch | 36.3 ms | 36.3 ms | 36.5 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-keccak-batch-gates-rows1048576"></a>wall-batch | 38.5 ms | 38.2 ms | 38.7 ms | median | 5 |

<a id="t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>

## t = 5, n = 9, f = 4, streams = whitened, batch = gates, rows = 1048576

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.1 ms | 1.09 ms | 1.1 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>cpu-party-batch | 13.5 ms | 13.4 ms | 13.6 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-whitened-batch-gates-rows1048576"></a>wall-batch | 15.1 ms | 15 ms | 15.1 ms | median | 5 |

<a id="t5-n9-f4-streams-aes-batch-ties-rows851968"></a>

## t = 5, n = 9, f = 4, streams = aes, batch = ties, rows = 851968

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>bytes-batch | 206 kB | 206 kB | 206 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>cpu-coordinator-batch | 2.37 ms | 2.33 ms | 2.37 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>cpu-party-batch | 91.8 ms | 91.7 ms | 92.8 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>in-bytes-batch | 541 kB | 541 kB | 541 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-aes-batch-ties-rows851968"></a>wall-batch | 98.8 ms | 96.3 ms | 99.2 ms | median | 5 |

<a id="t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>

## t = 5, n = 9, f = 4, streams = keccak, batch = ties, rows = 851968

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>bytes-batch | 206 kB | 206 kB | 206 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>cpu-coordinator-batch | 2.44 ms | 2.42 ms | 3.03 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>cpu-party-batch | 141 ms | 140 ms | 143 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>in-bytes-batch | 541 kB | 541 kB | 541 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-keccak-batch-ties-rows851968"></a>wall-batch | 148 ms | 146 ms | 152 ms | median | 5 |

<a id="t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>

## t = 5, n = 9, f = 4, streams = whitened, batch = ties, rows = 851968

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>bytes-batch | 206 kB | 206 kB | 206 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>cpu-coordinator-batch | 2.37 ms | 2.37 ms | 2.43 ms | median | 5 |
| <a id="cpu-party-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>cpu-party-batch | 92.9 ms | 92.3 ms | 93.1 ms | median | 5 |
| <a id="in-bytes-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>in-bytes-batch | 541 kB | 541 kB | 541 kB | mean | 5 |
| <a id="rounds-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t5-n9-f4-streams-whitened-batch-ties-rows851968"></a>wall-batch | 98.3 ms | 97.8 ms | 98.4 ms | median | 5 |

<a id="t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>

## t = 7, n = 13, f = 6, streams = aes, batch = gates, rows = 1048576

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.36 ms | 1.36 ms | 1.37 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>cpu-party-batch | 34 ms | 34 ms | 34 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-aes-batch-gates-rows1048576"></a>wall-batch | 36 ms | 35.9 ms | 36 ms | median | 5 |

<a id="t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>

## t = 7, n = 13, f = 6, streams = keccak, batch = gates, rows = 1048576

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.47 ms | 1.47 ms | 1.48 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>cpu-party-batch | 342 ms | 342 ms | 343 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-keccak-batch-gates-rows1048576"></a>wall-batch | 344 ms | 344 ms | 346 ms | median | 5 |

<a id="t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>

## t = 7, n = 13, f = 6, streams = whitened, batch = gates, rows = 1048576

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.43 ms | 1.41 ms | 1.44 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>cpu-party-batch | 42 ms | 41.8 ms | 42.4 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-whitened-batch-gates-rows1048576"></a>wall-batch | 44.2 ms | 44 ms | 44.3 ms | median | 5 |

<a id="t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>

## t = 7, n = 13, f = 6, streams = aes, batch = ties, rows = 1179648

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>bytes-batch | 240 kB | 240 kB | 240 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>cpu-coordinator-batch | 3.97 ms | 3.81 ms | 5.29 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>cpu-party-batch | 176 ms | 175 ms | 179 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>in-bytes-batch | 798 kB | 798 kB | 798 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-aes-batch-ties-rows1179648"></a>wall-batch | 186 ms | 186 ms | 188 ms | median | 5 |

<a id="t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>

## t = 7, n = 13, f = 6, streams = keccak, batch = ties, rows = 1179648

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>bytes-batch | 240 kB | 240 kB | 240 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>cpu-coordinator-batch | 5.52 ms | 4.09 ms | 5.53 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>cpu-party-batch | 956 ms | 955 ms | 959 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>in-bytes-batch | 798 kB | 798 kB | 798 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-keccak-batch-ties-rows1179648"></a>wall-batch | 974 ms | 974 ms | 979 ms | median | 5 |

<a id="t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>

## t = 7, n = 13, f = 6, streams = whitened, batch = ties, rows = 1179648

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>bytes-batch | 240 kB | 240 kB | 240 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>cpu-coordinator-batch | 3.78 ms | 3.72 ms | 3.79 ms | median | 5 |
| <a id="cpu-party-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>cpu-party-batch | 196 ms | 192 ms | 196 ms | median | 5 |
| <a id="in-bytes-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>in-bytes-batch | 798 kB | 798 kB | 798 kB | mean | 5 |
| <a id="rounds-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t7-n13-f6-streams-whitened-batch-ties-rows1179648"></a>wall-batch | 206 ms | 204 ms | 207 ms | median | 5 |

<a id="t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>

## t = 9, n = 17, f = 8, streams = aes, batch = gates, rows = 1048576

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.68 ms | 1.65 ms | 1.68 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>cpu-party-batch | 308 ms | 308 ms | 308 ms | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-aes-batch-gates-rows1048576"></a>wall-batch | 311 ms | 311 ms | 311 ms | median | 5 |

<a id="t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>

## t = 9, n = 17, f = 8, streams = keccak, batch = gates, rows = 1048576

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.79 ms | 1.77 ms | 1.8 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>cpu-party-batch | 4.57 s | 4.57 s | 4.59 s | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-keccak-batch-gates-rows1048576"></a>wall-batch | 4.59 s | 4.58 s | 4.59 s | median | 5 |

<a id="t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>

## t = 9, n = 17, f = 8, streams = whitened, batch = gates, rows = 1048576

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>cpu-coordinator-batch | 1.69 ms | 1.68 ms | 1.69 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>cpu-party-batch | 418 ms | 418 ms | 419 ms | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>in-bytes-batch | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>rounds-batch | 27 | 27 | 27 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-whitened-batch-gates-rows1048576"></a>wall-batch | 421 ms | 420 ms | 422 ms | median | 5 |

<a id="t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>

## t = 9, n = 17, f = 8, streams = aes, batch = ties, rows = 1507328

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>bytes-batch | 273 kB | 273 kB | 273 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>cpu-coordinator-batch | 5.51 ms | 5.41 ms | 5.53 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>cpu-party-batch | 1.16 s | 1.15 s | 1.16 s | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>in-bytes-batch | 1.05 MB | 1.05 MB | 1.05 MB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-aes-batch-ties-rows1507328"></a>wall-batch | 1.17 s | 1.17 s | 1.17 s | median | 5 |

<a id="t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>

## t = 9, n = 17, f = 8, streams = keccak, batch = ties, rows = 1507328

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>bytes-batch | 273 kB | 273 kB | 273 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>cpu-coordinator-batch | 8.21 ms | 8 ms | 8.23 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>cpu-party-batch | 14.3 s | 14.2 s | 14.3 s | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>in-bytes-batch | 1.05 MB | 1.05 MB | 1.05 MB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-keccak-batch-ties-rows1507328"></a>wall-batch | 14.4 s | 14.2 s | 14.4 s | median | 5 |

<a id="t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>

## t = 9, n = 17, f = 8, streams = whitened, batch = ties, rows = 1507328

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>bytes-batch | 273 kB | 273 kB | 273 kB | mean | 5 |
| <a id="cpu-coordinator-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>cpu-coordinator-batch | 5.54 ms | 5.53 ms | 5.74 ms | median | 5 |
| <a id="cpu-party-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>cpu-party-batch | 1.48 s | 1.48 s | 1.48 s | median | 5 |
| <a id="in-bytes-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>in-bytes-batch | 1.05 MB | 1.05 MB | 1.05 MB | mean | 5 |
| <a id="rounds-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>rounds-batch | 18 | 18 | 18 | mean | 5 |
| <a id="wall-batch-t9-n17-f8-streams-whitened-batch-ties-rows1507328"></a>wall-batch | 1.5 s | 1.49 s | 1.5 s | median | 5 |
