# Measured costs: the engine of Glaze

Keys are dealt in these rows. They hold the engine's session with the expansion of its reference string; the signer's own steps of the pool are in Glaze's rows. See the [page](../../ideas/test-hidden/glaze.md), [specification](../../specs/glaze.md), [glaze-engine](../../code/glaze/engine).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Words in the settings: *block*: the attempts of a block; *format*: ML-DSA-65 or ML-DSA-87.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh glaze-engine 8-of-8 12-of-12` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:13:19:13 as=25` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:13:19:13` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-engine 16-of-16 20-of-20` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:17:25:17` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:17:25:17 as=26` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=65:17:25:18` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:13:19:19` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=65:17:25:25` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=65:17:25:25 as=16` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh glaze-engine row=87:17:25:25` | measured, 8 | `5f144c4c6d6a` |

<a id="t8-n8-f7-attempts16380-chain13"></a>

## t = 8, n = 8, f = 7, attempts = 16380, chain = 13

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t8-n8-f7-attempts16380-chain13"></a>bytes-attempt | 1.44 kB | 1.44 kB | 1.44 kB | mean | 16380 |
| <a id="bytes-pool-t8-n8-f7-attempts16380-chain13"></a>bytes-pool | 25.7 MB | 25.7 MB | 25.7 MB | mean | 1 |
| <a id="bytes-pool-fixed-t8-n8-f7-attempts16380-chain13"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t8-n8-f7-attempts16380-chain13"></a>cpu-party-attempt | 445 µs | 445 µs | 445 µs | median | 16380 |
| <a id="cpu-party-pool-t8-n8-f7-attempts16380-chain13"></a>cpu-party-pool | 8.26 s | 8.26 s | 8.26 s | median | 1 |
| <a id="in-bytes-attempt-t8-n8-f7-attempts16380-chain13"></a>in-bytes-attempt | 1.18 kB | 1.18 kB | 1.18 kB | mean | 16380 |
| <a id="in-bytes-pool-t8-n8-f7-attempts16380-chain13"></a>in-bytes-pool | 22.4 MB | 22.4 MB | 22.4 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t8-n8-f7-attempts16380-chain13"></a>in-bytes-pool-fixed | 3.06 MB | 3.06 MB | 3.06 MB | mean | 1 |
| <a id="rounds-pool-t8-n8-f7-attempts16380-chain13"></a>rounds-pool | 21 | 21 | 21 | mean | 1 |
| <a id="wall-pool-t8-n8-f7-attempts16380-chain13"></a>wall-pool | 9.13 s | 9.13 s | 9.13 s | median | 1 |

<a id="t12-n12-f11-attempts16380-chain16"></a>

## t = 12, n = 12, f = 11, attempts = 16380, chain = 16

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t12-n12-f11-attempts16380-chain16"></a>bytes-attempt | 1.58 kB | 1.58 kB | 1.58 kB | mean | 16380 |
| <a id="bytes-pool-t12-n12-f11-attempts16380-chain16"></a>bytes-pool | 28.1 MB | 28.1 MB | 28.1 MB | mean | 1 |
| <a id="bytes-pool-fixed-t12-n12-f11-attempts16380-chain16"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t12-n12-f11-attempts16380-chain16"></a>cpu-party-attempt | 491 µs | 491 µs | 491 µs | median | 16380 |
| <a id="cpu-party-pool-t12-n12-f11-attempts16380-chain16"></a>cpu-party-pool | 9.22 s | 9.22 s | 9.22 s | median | 1 |
| <a id="in-bytes-attempt-t12-n12-f11-attempts16380-chain16"></a>in-bytes-attempt | 1.29 kB | 1.29 kB | 1.29 kB | mean | 16380 |
| <a id="in-bytes-pool-t12-n12-f11-attempts16380-chain16"></a>in-bytes-pool | 24.5 MB | 24.5 MB | 24.5 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t12-n12-f11-attempts16380-chain16"></a>in-bytes-pool-fixed | 3.35 MB | 3.35 MB | 3.35 MB | mean | 1 |
| <a id="rounds-pool-t12-n12-f11-attempts16380-chain16"></a>rounds-pool | 24 | 24 | 24 | mean | 1 |
| <a id="wall-pool-t12-n12-f11-attempts16380-chain16"></a>wall-pool | 10.4 s | 10.4 s | 10.4 s | median | 1 |

<a id="t13-n13-f12-attempts16380-chain13-format87-block12"></a>

## t = 13, n = 13, f = 12, attempts = 16380, chain = 13, format = 87, block = 12

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t13-n13-f12-attempts16380-chain13-format87-block12"></a>bytes-attempt | 1.45 kB | 1.45 kB | 1.45 kB | mean | 16380 |
| <a id="bytes-pool-t13-n13-f12-attempts16380-chain13-format87-block12"></a>bytes-pool | 25.8 MB | 25.8 MB | 25.8 MB | mean | 1 |
| <a id="bytes-pool-fixed-t13-n13-f12-attempts16380-chain13-format87-block12"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t13-n13-f12-attempts16380-chain13-format87-block12"></a>cpu-party-attempt | 428 µs | 428 µs | 428 µs | median | 16380 |
| <a id="cpu-party-pool-t13-n13-f12-attempts16380-chain13-format87-block12"></a>cpu-party-pool | 8.4 s | 8.4 s | 8.4 s | median | 1 |
| <a id="in-bytes-attempt-t13-n13-f12-attempts16380-chain13-format87-block12"></a>in-bytes-attempt | 1.16 kB | 1.16 kB | 1.16 kB | mean | 16380 |
| <a id="in-bytes-pool-t13-n13-f12-attempts16380-chain13-format87-block12"></a>in-bytes-pool | 22.6 MB | 22.6 MB | 22.6 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t13-n13-f12-attempts16380-chain13-format87-block12"></a>in-bytes-pool-fixed | 3.65 MB | 3.65 MB | 3.65 MB | mean | 1 |
| <a id="rounds-pool-t13-n13-f12-attempts16380-chain13-format87-block12"></a>rounds-pool | 21 | 21 | 21 | mean | 1 |
| <a id="wall-pool-t13-n13-f12-attempts16380-chain13-format87-block12"></a>wall-pool | 9.65 s | 9.65 s | 9.65 s | median | 1 |

<a id="t13-n13-f12-attempts16380-chain14-format87-block18"></a>

## t = 13, n = 13, f = 12, attempts = 16380, chain = 14, format = 87, block = 18

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t13-n13-f12-attempts16380-chain14-format87-block18"></a>bytes-attempt | 1.49 kB | 1.49 kB | 1.49 kB | mean | 16380 |
| <a id="bytes-pool-t13-n13-f12-attempts16380-chain14-format87-block18"></a>bytes-pool | 26.6 MB | 26.6 MB | 26.6 MB | mean | 1 |
| <a id="bytes-pool-fixed-t13-n13-f12-attempts16380-chain14-format87-block18"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t13-n13-f12-attempts16380-chain14-format87-block18"></a>cpu-party-attempt | 450 µs | 450 µs | 450 µs | median | 16380 |
| <a id="cpu-party-pool-t13-n13-f12-attempts16380-chain14-format87-block18"></a>cpu-party-pool | 8.51 s | 8.51 s | 8.51 s | median | 1 |
| <a id="in-bytes-attempt-t13-n13-f12-attempts16380-chain14-format87-block18"></a>in-bytes-attempt | 1.2 kB | 1.2 kB | 1.2 kB | mean | 16380 |
| <a id="in-bytes-pool-t13-n13-f12-attempts16380-chain14-format87-block18"></a>in-bytes-pool | 23.3 MB | 23.3 MB | 23.3 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t13-n13-f12-attempts16380-chain14-format87-block18"></a>in-bytes-pool-fixed | 3.65 MB | 3.65 MB | 3.65 MB | mean | 1 |
| <a id="rounds-pool-t13-n13-f12-attempts16380-chain14-format87-block18"></a>rounds-pool | 22 | 22 | 22 | mean | 1 |
| <a id="wall-pool-t13-n13-f12-attempts16380-chain14-format87-block18"></a>wall-pool | 9.81 s | 9.81 s | 9.81 s | median | 1 |

<a id="t16-n16-f15-attempts16300-chain19"></a>

## t = 16, n = 16, f = 15, attempts = 16300, chain = 19

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t16-n16-f15-attempts16300-chain19"></a>bytes-attempt | 1.73 kB | 1.73 kB | 1.73 kB | mean | 16300 |
| <a id="bytes-pool-t16-n16-f15-attempts16300-chain19"></a>bytes-pool | 30.3 MB | 30.3 MB | 30.3 MB | mean | 1 |
| <a id="bytes-pool-fixed-t16-n16-f15-attempts16300-chain19"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t16-n16-f15-attempts16300-chain19"></a>cpu-party-attempt | 567 µs | 567 µs | 567 µs | median | 16300 |
| <a id="cpu-party-pool-t16-n16-f15-attempts16300-chain19"></a>cpu-party-pool | 10.2 s | 10.2 s | 10.2 s | median | 1 |
| <a id="in-bytes-attempt-t16-n16-f15-attempts16300-chain19"></a>in-bytes-attempt | 1.41 kB | 1.41 kB | 1.41 kB | mean | 16300 |
| <a id="in-bytes-pool-t16-n16-f15-attempts16300-chain19"></a>in-bytes-pool | 26.9 MB | 26.9 MB | 26.9 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t16-n16-f15-attempts16300-chain19"></a>in-bytes-pool-fixed | 4 MB | 4 MB | 4 MB | mean | 1 |
| <a id="rounds-pool-t16-n16-f15-attempts16300-chain19"></a>rounds-pool | 27 | 27 | 27 | mean | 1 |
| <a id="wall-pool-t16-n16-f15-attempts16300-chain19"></a>wall-pool | 12.1 s | 12.1 s | 12.1 s | median | 1 |

<a id="t17-n17-f16-attempts16356-chain16-format87-block47"></a>

## t = 17, n = 17, f = 16, attempts = 16356, chain = 16, format = 87, block = 47

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n17-f16-attempts16356-chain16-format87-block47"></a>bytes-attempt | 1.59 kB | 1.59 kB | 1.59 kB | mean | 16356 |
| <a id="bytes-pool-t17-n17-f16-attempts16356-chain16-format87-block47"></a>bytes-pool | 28.1 MB | 28.1 MB | 28.1 MB | mean | 1 |
| <a id="bytes-pool-fixed-t17-n17-f16-attempts16356-chain16-format87-block47"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t17-n17-f16-attempts16356-chain16-format87-block47"></a>cpu-party-attempt | 494 µs | 494 µs | 494 µs | median | 16356 |
| <a id="cpu-party-pool-t17-n17-f16-attempts16356-chain16-format87-block47"></a>cpu-party-pool | 9.46 s | 9.46 s | 9.46 s | median | 1 |
| <a id="in-bytes-attempt-t17-n17-f16-attempts16356-chain16-format87-block47"></a>in-bytes-attempt | 1.28 kB | 1.28 kB | 1.28 kB | mean | 16356 |
| <a id="in-bytes-pool-t17-n17-f16-attempts16356-chain16-format87-block47"></a>in-bytes-pool | 24.9 MB | 24.9 MB | 24.9 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t17-n17-f16-attempts16356-chain16-format87-block47"></a>in-bytes-pool-fixed | 4.03 MB | 4.03 MB | 4.03 MB | mean | 1 |
| <a id="rounds-pool-t17-n17-f16-attempts16356-chain16-format87-block47"></a>rounds-pool | 24 | 24 | 24 | mean | 1 |
| <a id="wall-pool-t17-n17-f16-attempts16356-chain16-format87-block47"></a>wall-pool | 11.2 s | 11.2 s | 11.2 s | median | 1 |

<a id="t17-n17-f16-attempts16375-chain15-format87-block25"></a>

## t = 17, n = 17, f = 16, attempts = 16375, chain = 15, format = 87, block = 25

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n17-f16-attempts16375-chain15-format87-block25"></a>bytes-attempt | 1.54 kB | 1.54 kB | 1.54 kB | mean | 16375 |
| <a id="bytes-pool-t17-n17-f16-attempts16375-chain15-format87-block25"></a>bytes-pool | 27.3 MB | 27.3 MB | 27.3 MB | mean | 1 |
| <a id="bytes-pool-fixed-t17-n17-f16-attempts16375-chain15-format87-block25"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t17-n17-f16-attempts16375-chain15-format87-block25"></a>cpu-party-attempt | 483 µs | 483 µs | 483 µs | median | 16375 |
| <a id="cpu-party-pool-t17-n17-f16-attempts16375-chain15-format87-block25"></a>cpu-party-pool | 9.25 s | 9.25 s | 9.25 s | median | 1 |
| <a id="in-bytes-attempt-t17-n17-f16-attempts16375-chain15-format87-block25"></a>in-bytes-attempt | 1.24 kB | 1.24 kB | 1.24 kB | mean | 16375 |
| <a id="in-bytes-pool-t17-n17-f16-attempts16375-chain15-format87-block25"></a>in-bytes-pool | 24.3 MB | 24.3 MB | 24.3 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t17-n17-f16-attempts16375-chain15-format87-block25"></a>in-bytes-pool-fixed | 4.03 MB | 4.03 MB | 4.03 MB | mean | 1 |
| <a id="rounds-pool-t17-n17-f16-attempts16375-chain15-format87-block25"></a>rounds-pool | 23 | 23 | 23 | mean | 1 |
| <a id="wall-pool-t17-n17-f16-attempts16375-chain15-format87-block25"></a>wall-pool | 10.9 s | 10.9 s | 10.9 s | median | 1 |

<a id="t18-n18-f17-attempts16368-chain22-format65-block372"></a>

## t = 18, n = 18, f = 17, attempts = 16368, chain = 22, format = 65, block = 372

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t18-n18-f17-attempts16368-chain22-format65-block372"></a>bytes-attempt | 1.87 kB | 1.87 kB | 1.87 kB | mean | 16368 |
| <a id="bytes-pool-t18-n18-f17-attempts16368-chain22-format65-block372"></a>bytes-pool | 32.8 MB | 32.8 MB | 32.8 MB | mean | 1 |
| <a id="bytes-pool-fixed-t18-n18-f17-attempts16368-chain22-format65-block372"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t18-n18-f17-attempts16368-chain22-format65-block372"></a>cpu-party-attempt | 574 µs | 574 µs | 574 µs | median | 16368 |
| <a id="cpu-party-pool-t18-n18-f17-attempts16368-chain22-format65-block372"></a>cpu-party-pool | 10.8 s | 10.8 s | 10.8 s | median | 1 |
| <a id="in-bytes-attempt-t18-n18-f17-attempts16368-chain22-format65-block372"></a>in-bytes-attempt | 1.52 kB | 1.52 kB | 1.52 kB | mean | 16368 |
| <a id="in-bytes-pool-t18-n18-f17-attempts16368-chain22-format65-block372"></a>in-bytes-pool | 29 MB | 29 MB | 29 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t18-n18-f17-attempts16368-chain22-format65-block372"></a>in-bytes-pool-fixed | 4.15 MB | 4.15 MB | 4.15 MB | mean | 1 |
| <a id="rounds-pool-t18-n18-f17-attempts16368-chain22-format65-block372"></a>rounds-pool | 30 | 30 | 30 | mean | 1 |
| <a id="wall-pool-t18-n18-f17-attempts16368-chain22-format65-block372"></a>wall-pool | 12.8 s | 12.8 s | 12.8 s | median | 1 |

<a id="t19-n19-f18-attempts16384-chain12-format87-block8"></a>

## t = 19, n = 19, f = 18, attempts = 16384, chain = 12, format = 87, block = 8

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t19-n19-f18-attempts16384-chain12-format87-block8"></a>bytes-attempt | 1.41 kB | 1.41 kB | 1.41 kB | mean | 16384 |
| <a id="bytes-pool-t19-n19-f18-attempts16384-chain12-format87-block8"></a>bytes-pool | 25.2 MB | 25.2 MB | 25.2 MB | mean | 1 |
| <a id="bytes-pool-fixed-t19-n19-f18-attempts16384-chain12-format87-block8"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t19-n19-f18-attempts16384-chain12-format87-block8"></a>cpu-party-attempt | 452 µs | 452 µs | 452 µs | median | 16384 |
| <a id="cpu-party-pool-t19-n19-f18-attempts16384-chain12-format87-block8"></a>cpu-party-pool | 8.41 s | 8.41 s | 8.41 s | median | 1 |
| <a id="in-bytes-attempt-t19-n19-f18-attempts16384-chain12-format87-block8"></a>in-bytes-attempt | 1.11 kB | 1.11 kB | 1.11 kB | mean | 16384 |
| <a id="in-bytes-pool-t19-n19-f18-attempts16384-chain12-format87-block8"></a>in-bytes-pool | 22.6 MB | 22.6 MB | 22.6 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t19-n19-f18-attempts16384-chain12-format87-block8"></a>in-bytes-pool-fixed | 4.35 MB | 4.35 MB | 4.35 MB | mean | 1 |
| <a id="rounds-pool-t19-n19-f18-attempts16384-chain12-format87-block8"></a>rounds-pool | 20 | 20 | 20 | mean | 1 |
| <a id="wall-pool-t19-n19-f18-attempts16384-chain12-format87-block8"></a>wall-pool | 9.98 s | 9.98 s | 9.98 s | median | 1 |

<a id="t20-n20-f19-attempts16280-chain21"></a>

## t = 20, n = 20, f = 19, attempts = 16280, chain = 21

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t20-n20-f19-attempts16280-chain21"></a>bytes-attempt | 1.83 kB | 1.83 kB | 1.83 kB | mean | 16280 |
| <a id="bytes-pool-t20-n20-f19-attempts16280-chain21"></a>bytes-pool | 32 MB | 32 MB | 32 MB | mean | 1 |
| <a id="bytes-pool-fixed-t20-n20-f19-attempts16280-chain21"></a>bytes-pool-fixed | 2.14 MB | 2.14 MB | 2.14 MB | mean | 1 |
| <a id="cpu-party-attempt-t20-n20-f19-attempts16280-chain21"></a>cpu-party-attempt | 620 µs | 620 µs | 620 µs | median | 16280 |
| <a id="cpu-party-pool-t20-n20-f19-attempts16280-chain21"></a>cpu-party-pool | 10.7 s | 10.7 s | 10.7 s | median | 1 |
| <a id="in-bytes-attempt-t20-n20-f19-attempts16280-chain21"></a>in-bytes-attempt | 1.48 kB | 1.48 kB | 1.48 kB | mean | 16280 |
| <a id="in-bytes-pool-t20-n20-f19-attempts16280-chain21"></a>in-bytes-pool | 28.6 MB | 28.6 MB | 28.6 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t20-n20-f19-attempts16280-chain21"></a>in-bytes-pool-fixed | 4.47 MB | 4.47 MB | 4.47 MB | mean | 1 |
| <a id="rounds-pool-t20-n20-f19-attempts16280-chain21"></a>rounds-pool | 29 | 29 | 29 | mean | 1 |
| <a id="wall-pool-t20-n20-f19-attempts16280-chain21"></a>wall-pool | 12.9 s | 12.9 s | 12.9 s | median | 1 |

<a id="t25-n25-f24-attempts16340-chain19-format65-block95"></a>

## t = 25, n = 25, f = 24, attempts = 16340, chain = 19, format = 65, block = 95

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t25-n25-f24-attempts16340-chain19-format65-block95"></a>bytes-attempt | 1.74 kB | 1.74 kB | 1.74 kB | mean | 16340 |
| <a id="bytes-pool-t25-n25-f24-attempts16340-chain19-format65-block95"></a>bytes-pool | 30.5 MB | 30.5 MB | 30.5 MB | mean | 1 |
| <a id="bytes-pool-fixed-t25-n25-f24-attempts16340-chain19-format65-block95"></a>bytes-pool-fixed | 2.15 MB | 2.15 MB | 2.15 MB | mean | 1 |
| <a id="cpu-party-attempt-t25-n25-f24-attempts16340-chain19-format65-block95"></a>cpu-party-attempt | 548 µs | 548 µs | 548 µs | median | 16340 |
| <a id="cpu-party-pool-t25-n25-f24-attempts16340-chain19-format65-block95"></a>cpu-party-pool | 10.3 s | 10.3 s | 10.3 s | median | 1 |
| <a id="in-bytes-attempt-t25-n25-f24-attempts16340-chain19-format65-block95"></a>in-bytes-attempt | 1.39 kB | 1.39 kB | 1.39 kB | mean | 16340 |
| <a id="in-bytes-pool-t25-n25-f24-attempts16340-chain19-format65-block95"></a>in-bytes-pool | 27.8 MB | 27.8 MB | 27.8 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t25-n25-f24-attempts16340-chain19-format65-block95"></a>in-bytes-pool-fixed | 5.14 MB | 5.14 MB | 5.14 MB | mean | 1 |
| <a id="rounds-pool-t25-n25-f24-attempts16340-chain19-format65-block95"></a>rounds-pool | 27 | 27 | 27 | mean | 1 |
| <a id="wall-pool-t25-n25-f24-attempts16340-chain19-format65-block95"></a>wall-pool | 12.6 s | 12.6 s | 12.6 s | median | 1 |

<a id="t25-n25-f24-attempts16350-chain17-format65-block50"></a>

## t = 25, n = 25, f = 24, attempts = 16350, chain = 17, format = 65, block = 50

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t25-n25-f24-attempts16350-chain17-format65-block50"></a>bytes-attempt | 1.64 kB | 1.64 kB | 1.64 kB | mean | 16350 |
| <a id="bytes-pool-t25-n25-f24-attempts16350-chain17-format65-block50"></a>bytes-pool | 29 MB | 29 MB | 29 MB | mean | 1 |
| <a id="bytes-pool-fixed-t25-n25-f24-attempts16350-chain17-format65-block50"></a>bytes-pool-fixed | 2.15 MB | 2.15 MB | 2.15 MB | mean | 1 |
| <a id="cpu-party-attempt-t25-n25-f24-attempts16350-chain17-format65-block50"></a>cpu-party-attempt | 508 µs | 508 µs | 508 µs | median | 16350 |
| <a id="cpu-party-pool-t25-n25-f24-attempts16350-chain17-format65-block50"></a>cpu-party-pool | 10.2 s | 10.2 s | 10.2 s | median | 1 |
| <a id="in-bytes-attempt-t25-n25-f24-attempts16350-chain17-format65-block50"></a>in-bytes-attempt | 1.31 kB | 1.31 kB | 1.31 kB | mean | 16350 |
| <a id="in-bytes-pool-t25-n25-f24-attempts16350-chain17-format65-block50"></a>in-bytes-pool | 26.5 MB | 26.5 MB | 26.5 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t25-n25-f24-attempts16350-chain17-format65-block50"></a>in-bytes-pool-fixed | 5.14 MB | 5.14 MB | 5.14 MB | mean | 1 |
| <a id="rounds-pool-t25-n25-f24-attempts16350-chain17-format65-block50"></a>rounds-pool | 25 | 25 | 25 | mean | 1 |
| <a id="wall-pool-t25-n25-f24-attempts16350-chain17-format65-block50"></a>wall-pool | 12.5 s | 12.5 s | 12.5 s | median | 1 |

<a id="t25-n25-f24-attempts16380-chain13-format87-block12"></a>

## t = 25, n = 25, f = 24, attempts = 16380, chain = 13, format = 87, block = 12

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t25-n25-f24-attempts16380-chain13-format87-block12"></a>bytes-attempt | 1.45 kB | 1.45 kB | 1.45 kB | mean | 16380 |
| <a id="bytes-pool-t25-n25-f24-attempts16380-chain13-format87-block12"></a>bytes-pool | 26 MB | 26 MB | 26 MB | mean | 1 |
| <a id="bytes-pool-fixed-t25-n25-f24-attempts16380-chain13-format87-block12"></a>bytes-pool-fixed | 2.15 MB | 2.15 MB | 2.15 MB | mean | 1 |
| <a id="cpu-party-attempt-t25-n25-f24-attempts16380-chain13-format87-block12"></a>cpu-party-attempt | 485 µs | 485 µs | 485 µs | median | 16380 |
| <a id="cpu-party-pool-t25-n25-f24-attempts16380-chain13-format87-block12"></a>cpu-party-pool | 9.16 s | 9.16 s | 9.16 s | median | 1 |
| <a id="in-bytes-attempt-t25-n25-f24-attempts16380-chain13-format87-block12"></a>in-bytes-attempt | 1.15 kB | 1.15 kB | 1.15 kB | mean | 16380 |
| <a id="in-bytes-pool-t25-n25-f24-attempts16380-chain13-format87-block12"></a>in-bytes-pool | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="in-bytes-pool-fixed-t25-n25-f24-attempts16380-chain13-format87-block12"></a>in-bytes-pool-fixed | 5.05 MB | 5.05 MB | 5.05 MB | mean | 1 |
| <a id="rounds-pool-t25-n25-f24-attempts16380-chain13-format87-block12"></a>rounds-pool | 21 | 21 | 21 | mean | 1 |
| <a id="wall-pool-t25-n25-f24-attempts16380-chain13-format87-block12"></a>wall-pool | 11.3 s | 11.3 s | 11.3 s | median | 1 |
