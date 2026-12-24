# Clock frequency and warm-up of wide vector units

The programs here measure, for [this note](../../README.md) on P-384 and P-521, how the width and density of vector code affect the clock frequency and throughput of an x86 server core. They use loops of instructions and calls of the [C implementation](../../code/small/C.md). The loops are not specific to elliptic curves. Because it needs no performance counters, the main program, `clock`, can run in cloud virtual machines. A second program, `counted`, runs several threads and reads counters on machines that provide them. The script `pauses.sh` times the C implementation's [calls separated by pauses](#calls-with-pauses).

- *Ice Lake and Cascade Lake.* Any 512-bit instruction, even one on a mispredicted path, drops the clock to [0.94 and 0.85 of its full value](#frequency-levels), and dense 512-bit multiplications (enough of them per cycle to reach the lowest frequency level, described below) drop it to 0.79 and 0.73, until 1.1 and 0.67 ms after the code ends. Wide units (256 and 512 bits) left unused for 0.65 to 0.70 ms are powered down and afterwards warm up slowly ([power-down and warm-up](#power-down-and-warm-up)). Which short bursts of 256-bit code lower the clock is described by a [weighted count of operations per cycle](#density-threshold).
- *Sapphire and Granite Rapids.* No power-down is visible within 5 and 1.5 ms. After a call of dense code the clock can stay at 0.97 for 4 ms. Here additions also [count towards the density threshold](#thresholds-on-sapphire-and-granite-rapids).
- *Calls with pauses.* On Ice Lake the cheapest backend [changes with the pause](#calls-with-pauses) between calls. On Sapphire, Emerald and Granite Rapids fences between multiplications [keep the cost flat](#fences) in cases where dense code would lower the clock, at least while the other thread of the core is idle.
- *Zen 3, 4 and 5.* A core's clock [does not track](#zen) the code running on that core. The load on other cores matters: it slows occasional dense code on Zen 3, and vector code on many cores lowers the largely shared clock of Zen 5.

Each processor was measured on between one and three hosts, most of which were virtual machines, some of them shared. The levels vary from part to part. The weighted counts assign each kind of operation a weight fitted to evenly paced loops, which were 17 µs bursts on Ice Lake and Cascade Lake and 3 ms streams on Sapphire and Granite Rapids. [Chapter 11](../../writeup/11-machine.md) explains the effects. It also discusses how far [the rule for frequency transitions](../../writeup/11-machine.md#a-rule-for-frequency-transitions) holds for real routines and how these results determine the cheapest register width on a server.

Core cycles cannot be compared across a change of frequency. On this page, "cycles" therefore means time at the *full clock*, the clock of scalar code (the *scalar clock* of the chapters), and frequency levels are given as fractions of the full clock.

## Results

This section covers Ice Lake and Cascade Lake; [other processors](#other-processors) follow. A *stream* is a loop that executes independent instructions on random operands. A *mixture* is a stream made of several kinds of instruction, evenly interleaved and filled out with no-ops to the issue width (5 on Ice Lake, 4 on Cascade Lake). A *burst* is a short stream. A *trial* runs scalar code followed by either a stream or one call of an implementation, and reads the clock the whole time. The [method](#method) lists the experiments and the hosts.

### Frequency levels

Wide vector code brings the clock down, and the lower level lasts beyond the end of the code. Below are medians over processes, the separate runs of a program, with each level written as a fraction of the full clock ([levels.txt](results/levels.txt)).

| | Ice Lake | Cascade Lake |
|---|---|---|
| full clock | 3.4 GHz | 3.4 GHz |
| 128-bit code; 256-bit additions, shuffles, loads | 1.00 | 1.00 |
| dense 256-bit multiplications in registers | 1.00 (0.94 in about a quarter of the samples after the first ms) | 0.85 |
| any 512-bit instruction, also on a mispredicted path | 0.94 | 0.85 |
| dense 512-bit multiplications | 0.79 | 0.73 |
| the clock drops after | 0.13 to 0.16 ms | 0.04 ms |
| it stays low after the end for | 1.1 ms | 0.67 ms |
| loss to scalar work after one 512-bit instruction | about 195,000 cycles | 330,000 cycles |

The loss is a median minus the corresponding figure for a trial without the instruction; the mean on Ice Lake is about 240,000. It reflects the lower clock and nothing else: the halts of the core at a frequency transition are not included.

The levels depend on the part. On a second Ice Lake host (Xeon 8375C, virtual machine, 3.5 GHz, [ice-lake-8375c](results/ice-lake-8375c/)) any 512-bit instruction brings the level to 0.97 and dense 512-bit multiplications bring it to 0.80; the clock is held down for 1.05 ms, a loss of around 100,000 cycles.

### Power-down and warm-up

A pause in which no wide instruction executes causes the wide units to power down, and their restart is slow. The warm-up times on Cascade Lake are rough, since the first 50 µs have the fewest samples.

| | Ice Lake | Cascade Lake |
|---|---|---|
| wide units are powered down after | 0.65 to 0.70 ms | 0.65 to 0.70 ms |
| then wide vector code runs at about a quarter of its rate for | 0.12 ms | 25 µs or less |
| dense multiplications reach their steady rate after | 0.12 ms (256 bits), 0.35 ms (512) | 50 to 75 µs |

### Density threshold

A weighted count describes whether a mixture lowers the clock. Each kind of operation is given a weight, and once the summed weights of the operations in one cycle reach a threshold, the clock drops (the programs and their output label the threshold *line*). Additions, shuffles and scalar loads show no weight, and neither do broadcasts, which are tried on Ice Lake only.

| | Ice Lake | Cascade Lake |
|---|---|---|
| threshold at which 256-bit code lowers the clock | 2.20 (2.18 to 2.21) | 0.72 (0.69 to 0.75) |
| weight of a 256-bit and a 128-bit multiplication | 1, 0.65 (0.64 to 0.68) | 1, 0.58 (0 with clean upper halves) |
| of a vector load, a vector store, a 64-bit store | 0.35, 0.7, 0.2 | 0.13, about 0.3, 0 |
| range for a vector load and a 256-bit store | 0.31 to 0.38, 0.68 to 0.76 | 0.09 to 0.19, 0.25 to 0.38 |
| 512-bit multiplications per cycle for the lowest level | 1.16 (1.13 to 1.19) | 0.72 (0.63 to 0.75) |
| weight of a load and a store at that level | 0.06 to 0.19, 0.13 to 0.38 | 0 to 0.19, 0 to 0.63 |

The weights are fitted to evenly paced loops ([weights.txt](results/weights.txt)). The ranges span the values that separate mixtures lowering the clock in fewer than 20% of trials from mixtures lowering it in more than 80%. The experiment `dirty` sets the weight 0.58 by running 128-bit multiplications both with clean (zero) and with non-zero upper halves of the registers, the bits above 128; the weight is the threshold divided by the rate at which the multiplications with non-zero upper halves lower the clock (0.72 / 1.25).

The threshold on Cascade Lake is soft: within 0.08 below it, mixtures containing stores lower the clock in a third to two thirds of trials. On both cores and at any count, code that is purely 128-bit with clean upper halves lowers the clock in at most 3% of the trials of an experiment, and in at most 5% of those of one process.

### Mispredicted paths and carry chains

Fetching a 512-bit instruction, here an FMA, on a mispredicted path is enough to lower the clock, up to a distance of a few hundred instructions, which a busy sibling thread halves (to 176 on Ice Lake). An `lfence` stops it only when at least three instructions stand between the fence and the FMA: with two or fewer, the FMA keeps acting at some alignments ([Cascade Lake](results/cascade-lake/reach-fenced.csv), [Ice Lake, Xeon 8375C](results/ice-lake-8375c/reach-fenced.csv)). The first two rows of the table give the distance and the slowdown.

The last row comes from a separate experiment on scalar code. It times a product of 6 × 6 words and shows that the best way to start a carry chain differs between cores.

| | Ice Lake | Cascade Lake |
|---|---|---|
| no-ops within which a mispredicted 512-bit FMA has an effect | 344 | 216 |
| slowdown of scalar work within that distance, as a ratio of times | 1.06 | 1.15 |
| 6 × 6 product by clc + adc, add + adc, adcx/adox | 42, 49, 50 cycles | 52, 54, 46 cycles |

## Other processors

The stored streams come from two hosts for Granite Rapids and from one host for each of Sapphire Rapids, Zen 3, Zen 4 and Zen 5. The calls in this section are the fixed-base multiplication [k]G and ECDH of the C implementation, in the builds that [a table below](#calls-with-pauses) defines. The build `small` is what detection selects. Most others name a backend: `small-ifma512`, for example, is the backend ifma at 512 bits without the fences that space out multiplications and without [routines](../../code/small/MACHINE.md#routines), which carry out a whole scalar multiplication in assembly. Pairs of numbers give P-384 first.

### Granite Rapids

No power-down shows within 1.5 ms. At every pause from 10 µs to 1.5 ms, 19,200 multiplications need 12 to 14 thousand cycles at 256 bits and 19 to 21 thousand at 512. A mispredicted FMA has an effect up to 496 no-ops away, and none behind an `lfence`; the 6 × 6 product needs 41, 37 and 46 cycles, ordered as in the table above.

The two hosts give different levels. The bare-metal host (Xeon 6975P-C, with counters) runs mixtures at 3.9, 3.8 or 3.5 GHz at 256 bits, and at 3.8, 3.5 or 3.2 at 512 ([granite-rapids-counted](results/granite-rapids-counted/)). On the second host, scalar code and streams of 128 and 256 bits in registers run at 3.9 GHz, but 512-bit multiplications, even at one instruction in 24, immediately pull the clock down to 0.92 of that level, and the clock recovers as soon as the stream ends. That host is busy and few of its trials are undisturbed (one process for the levels, three for power-down and two for the product).

On bare metal, the time that the clock spends at a reduced frequency varies with the density of the code and with the spacing of the calls. The rows on single instructions and streams come from [show.txt](results/granite-rapids-counted/show.txt), and the rows on calls come from [hold-calls.csv](results/granite-rapids-counted/hold-calls.csv) and [its repeat](results/granite-rapids-counted/hold-calls-repeat.csv), taken on a host of the same kind.

| code | after it ends |
|---|---|
| one 512-bit multiplication, also on a mispredicted path | the core halts for 1.4 µs (5,400 cycles) within the first 6 µs |
| [k]G, and ECDH on P-384, in `small-ifma512`, and [k]G on P-521 in `small`, which has the same width, with pauses up to 0.2 ms | 3.8 GHz throughout the pause |
| the same calls with pauses from 0.3 ms on | 3.9; the call, which starts at 3.9, takes about 7,000 (P-384) or 11,000 (P-521) cycles longer |
| [k]G and ECDH in `small-ifma128`; ECDH in `small`; P-384 in `small-ifma256` and `small-mulx` | 3.9 |
| ECDH on P-521 in `small-ifma256`, `small-ifma512` and `small-mulx`; [k]G on P-384 in `small-avx2` | 3.8 for 4 ms, a median loss of about 400,000 cycles |
| ECDH on P-521 in `small-no-routines`, which adds fences to `small-ifma256` | 3.8 for less than 0.1 ms, a loss of at most 8,000 cycles |
| ECDH on P-521 in `small-ifma512-loops`, which runs at 3.5 | 3.5 for most of a pause up to 0.2 ms; 3.9 from 0.3 ms on |
| 3 ms of two 512-bit multiply-adds and 1.5 loads a cycle, which run at 3.2 | 3.8 for 1.2 ms |

### Sapphire Rapids

A Xeon 8488C (virtual machine, no counters) does not power down any unit within 5 ms ([wake-15.csv](results/sapphire-rapids/wake-15.csv)). With scalar code at 3.2 GHz, as in these runs, dense calls lower the clock: if they are spaced 5 ms or more apart, they leave it at 0.97 for 4 ms, so that 390,000 cycles are lost. The calls divide into the following groups ([hold-calls.csv](results/sapphire-rapids/hold-calls.csv), [repeat](results/sapphire-rapids/hold-calls-repeat.csv)).

- *The clock falls in this way* after ECDH with IFMA at 256 or 512 bits without fences on both curves, and after avx2. On P-521 it also falls after [k]G in `small-unfenced` and after mulx without routines, which performs additions in 256-bit registers.
- *The clock holds*, with pauses of 0.03 ms or more, after the calls of `small` and `small-no-routines` (which are fenced except in the short [k]G on P-384), after the calls of ifma128 and after the calls of mulx on P-384.

Back to back, avx2, and IFMA without fences or routines on P-521, run at 2.7 GHz. Here and on Emerald Rapids, once the pauses reach 0.1 to 0.15 ms, a call with IFMA at 256 bits or more takes 3 to 4 thousand cycles longer although the clock is unchanged; we have not isolated the cause.

### Emerald Rapids

A Xeon 8559C (virtual machine, 3.2 GHz) shows the same level and duration, but after fewer kinds of call ([hold-calls.csv](results/emerald-rapids/hold-calls.csv), [repeat](results/emerald-rapids/hold-calls-repeat.csv)).

- *The clock stays at 0.97 for 4 ms* after ECDH on P-521 in `small-ifma256`, `small-ifma512` and `small-ifma512-loops`, and after the avx2 calls other than ECDH on P-521. It does not after IFMA on P-384, but for the case below. With pauses of up to 0.1 to 0.3 ms, these calls, and also ECDH on P-521 in `small-no-routines`, leave the clock at 0.94.
- ECDH on P-521 in `small-unfenced` is *at the threshold*. The clock is low after most calls with pauses of up to 0.5 ms and after some calls with longer pauses. At those longer pauses the median loss is zero, and at 1 ms the upper quartile is 97,000 cycles. ECDH on P-521 in mulx and [k]G on P-521 without fences are also at the threshold, but at shorter pauses. ECDH on P-384 in `small-ifma512-loops` is at the threshold as well: with pauses of up to 0.3 ms the clock is low for a part of most pauses, and at 3 ms the server cost ranges from 201 to 265 thousand cycles across processes.

### Thresholds on Sapphire and Granite Rapids

Both cores again lower the clock when a weighted count of operations per cycle reaches a threshold, but this time additions are part of the count. Taking a 256-bit load as weight 1, additions and stores at that width weigh approximately 1. The fits are based on 298 mixtures per host, and other weights also separate the mixtures that lower the clock from those that do not ([fits.txt](results/fits.txt)).

| | Sapphire Rapids | Granite Rapids |
|---|---|---|
| weight of an IFMA multiply-add | 1.26 | 1.07 |
| threshold of the first transition to a lower frequency level, about | 3.3 | 3.5 |

### Zen

The clock of a core is not affected by the code it runs, and no unit powers down within 5 ms.

| | Zen 3 (EPYC 7R13) | Zen 4 (EPYC 9R14) | Zen 5 (EPYC 9R45) |
|---|---|---|---|
| host; scalar clock | virtual machine; 3.6 GHz | virtual machine; 3.3 to 3.7 GHz | bare metal, counters; 4.5 GHz |
| multiplications per cycle: 128, 256, 512 bits | 2, 2 | 2, 2, 1 | 2, 2, 2 |
| vector additions; loads | 4, 4; 2, 2 | 4, 4, 2; 2, 2, 1 | 4, 4, 4; 2, 2, 2 |
| clock under any stream on one core | 1.00 | 1.00 | 0.996 to 1.000 |
| warm-up, loss after a burst, power-down within 5 ms | none, apart from the slow start below | none | [none](results/zen-5/pause-streams.csv) |

The readings are next to each `show.txt` ([Zen 3](results/zen-3/show.txt), [Zen 4](results/zen-4/show.txt), [Zen 5](results/zen-5/show.txt)).

Activity on the other cores of the chip does have an effect. Zen 3 slows dense code that runs only occasionally, and the slowdown grows as the other cores get busier. On a busy host, a stream of 256-bit FMA spends its first 1.4 ms at 0.75 of its rate, with the clock unchanged (EPYC 7R13, [show.txt](results/zen-3/show.txt)). The table gives the time in µs of ECDH on P-521 when it runs once per millisecond on another host while other cores run the call of the first row back to back (EPYC 7B13, [neighbours.sh](neighbours.sh), [start-table.csv](results/zen-3/start-table.csv)).

| other cores at work | up to eight | fifteen | twenty-five |
|---|---|---|---|
| avx2 with its routine | 78 to 80 | 97 | 119 |
| mulx, which adds in 256-bit registers | 148 | 172 | 203 |
| AWS-LC | 243 | 243 | 251 |

The cores of Zen 5 largely run on a shared clock. When 46 of the 96 cores run ECDH with AWS-LC, that clock stays at 4.1 GHz (0.998 of its value under scalar code). When they run it with IFMA, that clock falls to the following fractions of its value, on the other cores as well (EPYC 9B45, two runs, [together-46.csv](results/zen-5/together-46.csv)).

| | 128 bits | 256 bits | 512 bits (`small`) |
|---|---|---|---|
| P-384 | 0.996 | 0.99 | 0.97 |
| P-521 | 0.994 | 0.98 | 0.93 |

## Calls with pauses

[pauses.sh](pauses.sh) times [k]G (`mul_base`) and ECDH of the C implementation, separating calls by 0.03 to 3 ms of scalar work, and it reports the [server cost](../README.md#server-cost) of the benchmark program one directory up, namely the call plus the time that the work following it loses. The builds differ in the [CPU feature word](../../code/small/C.md#choosing-the-backend), which selects the [backend](../../code/small/MACHINE.md#backends), its [settings](../../code/small/MACHINE.md#settings-by-core) and the [routines](../../code/small/MACHINE.md#routines).

| build | what runs |
|---|---|
| `small` (after the folder of the code) | detection's choice: mulx on Cascade Lake, avx2 on Zen 3, ifma on the other x86-64 cores, words and neon on Neoverse V1, sve on V2, each with the core's widths, fences and routines |
| `small-unfenced` | the same, with no-ops substituted for the fences that space out multiplications, in a copy of the assembly |
| `small-no-routines` | as `small`, but with the routines swapped for bytecode programs |
| `small-ifma128`, `small-ifma256` | ifma128; ifma at 256 bits throughout |
| `small-ifma512` | ifma with 512 bits wherever eight products are independent |
| `small-ifma512-loops` | the same, with the loops of doublings and column steps in 512 bits, as on Zen 5 |
| `small-avx2`, `small-mulx`, `small-portable` | these backends |
| `small-avx2-routines`, `small-mulx-routines` | avx2 with the routines of Zen 3, and mulx with the routines of Cascade Lake |

The builds named after a backend have no fences between multiplications, and they have no routines unless their name says otherwise. The table gives medians over six processes, in thousands of cycles at the full clock, for calls back to back (here the lower quartile of the call's own time) and for calls separated by pauses of 0.5 and 3 ms. Cascade Lake and Granite Rapids are bare metal and the other hosts are virtual machines; other workloads ran on all hosts. [Chapter 11](../../writeup/11-machine.md#server-cost-by-backend) plots and discusses the results.

<!-- pauses -->
| | build | P-384 [k]G | P-384 ECDH | P-521 [k]G | P-521 ECDH |
|---|---|---|---|---|---|
| [Ice Lake, Xeon 8375C, 3.5 GHz](results/ice-lake-8375c/pauses.csv) | small | 22 / 23 / 80 | 121 / 123 / 432 | 42 / 96 / 152 | 200 / 254 / 680 |
|  | small-no-routines | 26 / 27 / 96 | 121 / 123 / 433 | 42 / 96 / 150 | 201 / 254 / 696 |
|  | small-ifma128 | 42 / 43 / 44 | 199 / 202 / 204 | 70 / 71 / 72 | 324 / 325 / 331 |
|  | small-ifma512 | 27 / 469 / 212 | 148 / 564 / 570 | 43 / 483 / 254 | 241 / 602 / 805 |
|  | small-ifma512-loops | 28 / 468 / 211 | 222 / 551 / 1,125 | 44 / 481 / 258 | 225 / 675 / 1,163 |
|  | small-avx2 | 55 / 110 / 189 | 296 / 349 / 807 | 70 / 71 / 267 | 412 / 413 / 766 |
|  | small-mulx | 60 / 62 / 66 | 328 / 330 / 332 | 94 / 96 / 321 | 487 / 490 / 842 |
|  | small-mulx-routines | 50 / 50 / 48 | 276 / 277 / 281 | 94 / 96 / 320 | 423 / 426 / 764 |
|  | aws-lc | 191 / 192 / 204 | 530 / 532 / 530 | 284 / 286 / 306 | 770 / 773 / 776 |
| [Cascade Lake, 8259CL, 3.1 GHz](results/cascade-lake/pauses.csv) | small | 53 / 53 / 54 | 263 / 265 / 267 | 102 / 103 / 173 | 456 / 458 / 528 |
|  | small-no-routines | 65 / 66 / 70 | 345 / 347 / 350 | 102 / 103 / 170 | 532 / 534 / 608 |
|  | small-avx2 | 76 / 309 / 465 | 410 / 647 / 832 | 91 / 325 / 490 | 533 / 768 / 961 |
|  | small-avx2-routines | 76 / 310 / 465 | 411 / 647 / 830 | 91 / 325 / 490 | 418 / 653 / 836 |
|  | aws-lc | 198 / 199 / 205 | 552 / 553 / 557 | 295 / 296 / 301 | 766 / 768 / 771 |
| [Sapphire Rapids, 8488C, 3.2 GHz](results/sapphire-rapids/pauses.csv) | small | 21 / 26 / 28 | 133 / 139 / 145 | 41 / 45 / 46 | 207 / 211 / 214 |
|  | small-unfenced | 21 / 26 / 23 | 120 / 168 / 355 | 38 / 91 / 220 | 188 / 244 / 394 |
|  | small-no-routines | 24 / 30 / 30 | 151 / 157 / 163 | 46 / 50 / 52 | 245 / 253 / 255 |
|  | small-ifma128 | 39 / 40 / 44 | 196 / 198 / 204 | 64 / 65 / 67 | 312 / 313 / 317 |
|  | small-ifma256 | 24 / 30 / 31 | 120 / 169 / 343 | 44 / 87 / 134 | 218 / 279 / 409 |
|  | small-ifma512 | 22 / 34 / 34 | 119 / 172 / 338 | 38 / 95 / 216 | 215 / 282 / 426 |
|  | small-ifma512-loops | 22 / 35 / 35 | 177 / 234 / 404 | 38 / 97 / 217 | 210 / 276 / 415 |
|  | small-avx2 | 58 / 114 / 237 | 328 / 377 / 573 | 76 / 126 / 305 | 466 / 522 / 650 |
|  | small-mulx | 56 / 57 / 58 | 318 / 322 / 321 | 85 / 135 / 314 | 471 / 525 / 636 |
|  | small-mulx-routines | 47 / 49 / 49 | 266 / 267 / 278 | 85 / 135 / 313 | 414 / 444 / 500 |
|  | aws-lc | 168 / 174 / 175 | 470 / 476 / 473 | 260 / 277 / 277 | 700 / 701 / 698 |
| [Emerald Rapids, 8559C, 3.2 GHz](results/emerald-rapids/pauses.csv) | small | 22 / 27 / 27 | 124 / 130 / 132 | 40 / 44 / 47 | 185 / 190 / 190 |
|  | small-unfenced | 22 / 27 / 29 | 120 / 126 / 130 | 35 / 43 / 45 | 188 / 222 / 255 |
|  | small-no-routines | 22 / 27 / 29 | 124 / 130 / 131 | 44 / 50 / 51 | 203 / 227 / 224 |
|  | small-ifma128 | 39 / 41 / 45 | 196 / 198 / 200 | 64 / 66 / 67 | 312 / 313 / 318 |
|  | small-ifma256 | 24 / 29 / 32 | 120 / 126 / 126 | 39 / 46 / 50 | 196 / 256 / 381 |
|  | small-ifma512 | 22 / 27 / 28 | 119 / 126 / 129 | 34 / 43 / 45 | 194 / 262 / 412 |
|  | small-ifma512-loops | 23 / 28 / 27 | 185 / 198 / 250 | 34 / 44 / 44 | 186 / 245 / 455 |
|  | small-avx2 | 52 / 109 / 238 | 295 / 365 / 560 | 69 / 122 / 243 | 420 / 443 / 442 |
|  | small-mulx | 56 / 58 / 60 | 319 / 321 / 322 | 86 / 88 / 91 | 472 / 499 / 493 |
|  | small-mulx-routines | 47 / 48 / 49 | 267 / 268 / 271 | 86 / 88 / 90 | 409 / 412 / 413 |
|  | aws-lc | 168 / 175 / 176 | 472 / 475 / 478 | 261 / 281 / 285 | 699 / 699 / 700 |
| [Granite Rapids, 6975P-C, 3.9 GHz](results/granite-rapids-counted/pauses.csv) | small | 20 / 21 / 23 | 123 / 125 / 126 | 34 / 46 / 51 | 181 / 184 / 188 |
|  | small-unfenced | 20 / 21 / 26 | 116 / 118 / 122 | 34 / 45 / 46 | 181 / 183 / 189 |
|  | small-no-routines | 23 / 25 / 26 | 123 / 125 / 128 | 34 / 45 / 49 | 194 / 207 / 218 |
|  | small-ifma128 | 39 / 40 / 42 | 195 / 197 / 198 | 63 / 64 / 70 | 311 / 312 / 316 |
|  | small-ifma256 | 23 / 24 / 26 | 116 / 118 / 120 | 38 / 40 / 44 | 194 / 242 / 433 |
|  | small-ifma512 | 21 / 33 / 37 | 117 / 125 / 124 | 34 / 46 / 49 | 193 / 242 / 434 |
|  | small-ifma512-loops | 22 / 33 / 37 | 179 / 192 / 194 | 34 / 46 / 49 | 195 / 212 / 216 |
|  | small-avx2 | 55 / 107 / 289 | 314 / 354 / 350 | 66 / 69 / 72 | 404 / 422 / 431 |
|  | small-mulx | 54 / 56 / 59 | 304 / 306 / 309 | 86 / 90 / 93 | 482 / 534 / 716 |
|  | small-mulx-routines | 44 / 45 / 48 | 254 / 256 / 254 | 86 / 90 / 92 | 414 / 470 / 642 |
|  | aws-lc | 166 / 169 / 172 | 462 / 466 / 467 | 260 / 264 / 267 | 694 / 700 / 702 |
<!-- /pauses -->

A control, a scalar loop of 60 thousand cycles timed at the point where the call would be, has medians within 6% of 60 thousand cycles at every pause on these hosts, and within 13% in the scenarios below with a busy sibling thread. The noise of a total grows with the pause; at 3 ms single processes differ by several thousand cycles, which matters for [k]G. Processes disagree more when the clock is at stake. This happens on Sapphire Rapids in the builds that lower it (147 to 351 for ECDH on P-384 in `small-ifma256` at 3 ms), and in builds near a threshold, for example `small-unfenced` on Emerald Rapids (213 to 266 on P-521) and `small-mulx-routines` on Sapphire Rapids. The figures for [k]G on P-521 on Emerald Rapids come from a separate run, at 3.1 to 3.2 GHz. Separate runs also give the rows of P-384 in `small-mulx-routines`, the rows of ECDH on P-384 in `small-ifma512-loops` on the four cores with IFMA in the table, and the rows of ECDH on P-384 in `small` on Cascade Lake. For these rows the Ice Lake and Sapphire Rapids hosts were busier, and the Sapphire Rapids host ran scalar code at 2.8 to 3.2 GHz. Some have four or five processes, and values at 3 ms scatter widely. Beside the row for the loops on Sapphire Rapids, the other builds took 3 to 4% fewer cycles than in the table.

The files pauses.csv, linked in the table, give the least and the greatest value of each row and, for calls back to back, the clock that was read with them. They also hold further rows:

- the scenario `copy` (on Ice Lake and Cascade Lake), in which a copy of 1 KiB every 0.4 ms keeps the 256-bit unit active;
- the scenarios `busy-ecdh`, in which the other thread of the core runs AWS-LC's ECDH, and `busy-shell`, in which it runs an empty loop of bash (four processes; `busy-shell` on Sapphire, Emerald and Granite Rapids);
- the ECDH of the [Go implementation](../../go/README.md) on Cascade Lake, which on that core multiplies in AVX2 (`small-go`, three processes, with C calling into Go).

AMD and Arm cores ran fewer builds. Figures are again in thousands of cycles, with P-384 first.

- *[Zen 5](results/zen-5/pauses.csv)* (EPYC 9B45, otherwise idle, six processes). A pause of 3 ms adds at most 1.9 to a call of `small`, except for ECDH on P-384. The rows of ECDH on P-384 come from a noisier run of five processes, in which the three builds that run the same code read 84 to 92 at 3 ms. Here the loops in 512 bits pay. Back to back, ECDH costs 86 and 123 in `small`, 106 and 172 in `small-ifma512`, and 109 and 176 in `small-ifma256`.
- *[Zen 4](results/zen-4/pauses.csv)* (four processes). With these loops, ECDH takes 1.26 and 1.21 times as long as it does at 256 bits. The host was busy and its clock moved by 3 to 4%, so only ratios at short pauses count.
- *[Zen 3](results/zen-3/pauses.csv)* (EPYC 7R43, bare metal, busy, four processes). The cost of ECDH in avx2 rises from 278 on both curves to 346 and 301 at 3 ms, with a wide spread between processes (compare the occasional calls [above](#zen)).
- *[Neoverse V1](results/neoverse-v1/pauses.csv) and [V2](results/neoverse-v2/pauses.csv)* (four processes each). A pause of 3 ms adds at most 2.3 to a call of `small` on V1 and 5 to 6 on V2. On a V2 host with nearly all cores busy and at the same clock, ECDH in `small` takes 15 to 17% longer back to back while AWS-LC and [k]G stay the same to within 3%, and the pause adds 11 to 20 ([pauses-busy.csv](results/neoverse-v2/pauses-busy.csv)).

### Fences

The table gives the cost of ECDH without the fences divided by its cost with them, back to back and at 3 ms. The ratios are `small-unfenced` over `small` and, for the bytecode programs, `small-ifma256` over `small-no-routines`. The row AWS-LC is the scenario `busy-ecdh`, and the row bash is the scenario `busy-shell`. On Emerald and Granite Rapids, `small` runs the programs for P-384, and on Granite Rapids the routine for P-521 has no fences.

<!-- fences -->
| | other thread | P-384: small | programs | P-521: small | programs |
|---|---|---|---|---|---|
| Sapphire Rapids | idle | 0.90 / 2.45 | 0.79 / 2.11 | 0.91 / 1.85 | 0.89 / 1.60 |
|  | AWS-LC | 0.90 / 1.48 | 0.78 / 1.37 | 0.92 / 0.95 | 0.88 / 1.13 |
|  | bash | 0.91 / 1.93 | 0.86 / 1.67 | 0.97 / 0.96 | 0.94 / 0.96 |
| Emerald Rapids | idle | 0.97 / 0.99 | 0.97 / 0.96 | 1.02 / 1.34 | 0.97 / 1.70 |
|  | AWS-LC | 0.96 / 1.03 | 0.96 / 0.97 | 0.99 / 1.01 | 0.98 / 0.95 |
|  | bash | 0.93 / 1.48 | 0.93 / 1.61 | 1.00 / 0.99 | 0.97 / 1.66 |
| Granite Rapids | idle | 0.94 / 0.96 | 0.94 / 0.94 | 1.00 / 1.01 | 1.00 / 1.98 |
|  | AWS-LC | 0.95 / 1.08 | 0.95 / 1.12 | 1.00 / 1.04 | 0.98 / 1.28 |
|  | bash | 0.97 / 1.41 | 0.97 / 1.48 | 1.00 / 1.00 | 0.98 / 0.99 |
<!-- /fences -->

The fences give a net gain when the call would lower the clock without them and does not lower it with them. Whether that happens also depends on the other thread, whose operations seem to count towards the same threshold.

- *ECDH on P-384.* On Emerald and Granite Rapids the fences gain nothing when the other thread is idle, and they save about a third of the cost at 3 ms when it runs the loop of bash. On Sapphire Rapids they gain in all three settings. In another run with bash on the other thread, `small` is near the threshold even with its fences, costing 64 to 93 µs at 3 ms depending on the process, while the programs cost 64 to 66 µs ([loaded.csv](../results/loaded.csv), run *sibling*).
- *ECDH on P-521.* The fences of `small` gain nothing when the other thread is busy.
- *[k]G on P-521.* On Sapphire Rapids, with the other thread idle, the fences lower the cost at 3 ms from 220 thousand cycles to 46. On Emerald Rapids they gain little for that call alone. Back to back the call costs 40 thousand cycles with the fences and 35 without them. At 0.1 ms it costs 43 with them and 45 without, and at 0.5 ms and above it costs 1 to 2 more with them than without.
- *Verification with per-key tables on Emerald Rapids* ([pauses-keys.csv](results/emerald-rapids/pauses-keys.csv)). On P-521 the fences raise the cost back to back from 47 to 55 thousand cycles. At 3 ms they lower it from 209 to 69 with the other thread idle and from 155 to 93 while that thread runs bash, and they raise it from 88 to 94 while that thread runs AWS-LC. On P-384 they raise the cost back to back from 27.4 to 29.5, and they gain only beside bash at pauses of 0.03 and 0.1 ms. Their gain shows [among other loads](#calls-among-other-loads).

With the loop of bash on the other thread, the cost of ECDH on Granite Rapids rises with the pause in all six builds run there, including ifma128. At 3 ms `small` costs 288 thousand cycles on P-384 and 500 on P-521, compared with 172 on P-384 and 257 on P-521 back to back.

### The clock after a call

The experiment `hold` in `counted` reads the clock after the same calls, without the [probe](#method) that detects a busy sibling thread. It records the time of the call, how long the clock stays low, the level at which it stays, and the cycles lost; these go to hold-calls.csv, and those of a second pair of processes go to hold-calls-repeat.csv. The results for [Granite](#granite-rapids), [Sapphire](#sapphire-rapids) and [Emerald Rapids](#emerald-rapids) are above. On [Cascade Lake](results/cascade-lake/hold-calls.csv) the clock reads 0.87 for 0.7 ms after every call in avx2 and stays at its full value after mulx. On [Ice Lake](results/ice-lake-8375c/hold-calls.csv), with pauses of up to 0.5 ms, the clock reads:

| after calls in | P-384 | P-521 |
|---|---|---|
| ifma128, mulx | 1.00 | 1.00 |
| ifma at 256 bits | 1.00 | 0.97 |
| avx2 | 0.97 | 1.00 |
| ifma at 512 bits | 0.80 | 0.80 |

The lower level after the calls of ifma on P-521 is not caused by a mispredicted path into 512-bit code: the clock reads the same after calls to a copy of `small` in which every 512-bit instruction is replaced by a no-op ([blank.py](blank.py), [hold-blank.csv](results/ice-lake-8375c/hold-blank.csv)).

### Calls among other loads

The program in [loads/](loads/main.go) times five calls of `small` (key generation, signing, ECDH, and verification without and with per-key tables, the latter named `verify_one`), one every 1.7 or 4 ms, among ordinary work. It reads the clock after every unit of work, in pairs of time windows, one with calls and one without. Its control runs a chain of dependent additions instead of the call. The hosts are of the kinds above.

A load is named by the work of the calling thread and of its sibling, with a slash between them: JSON (`json`), allocation (`alloc`), JSON with TLS records of 1,400 or 16,000 bytes sealed by AWS-LC (`tls1400`, `tls16000`), compression of the same 4 KiB again and again (`flate`), hash maps (`hash`), dependent additions (`chain`), independent integer work (`adds`), an empty loop of dash (`shell`) or nothing (`idle`). The name `same` means that the sibling does the same work and makes the same calls, so the core sees twice as many calls. A suffix such as `:300:36` marks a part load, in which both threads work for 36% of the time, in bursts of about 300 µs.

[loads.csv](results/loads.csv) gives the fall of the clock and the time that it costs the calling thread from one call to the next, as trimmed means over 17 to 28 pairs of windows from two processes (on Emerald Rapids the two curves ran separately, and the control has 56 pairs). Pairs that differ by 8% or more are attributed to other work on the host and excluded. The rows for Ice Lake give the loss per call, and the others the fall of the clock.

| | calls | load | fall of the clock, or loss per call |
|---|---|---|---|
| Ice Lake | all on P-521 | json/idle; JSON or allocation at part load | 27 to 31 µs; 6 to 31 µs |
| | all, P-384 / P-521 | flate/same; hash/same | 7 to 20 / 20 to 45 µs; up to 68 / 76 µs |
| Sapphire Rapids | ECDH, verification | chain/shell, tls16000/same, json/json | up to 2.7% (control: up to 0.7%) |
| Emerald Rapids | ECDH, verification without per-key tables | loads with TLS records; chain/shell | 0.4 to 4.9%; under other loads at most 0.4% |
| | verification with per-key tables on P-521 | chain/shell, json/shell | up to 2.4% |
| | the same on P-384; key generation, signing | all | below 0.2% |
| Granite Rapids | all | all | below 1.5%, mostly within the scatter of a busy host (control: −1.3 to 0.6%) |

The probe's reading is only an estimate of the loss. Two more files keep all pairs and also record the server cost to the calling thread, measured as the length of a round with a call minus the length of a round without one. They cover six loads each on Ice Lake (three hosts, 84 pairs) and on Emerald Rapids (28 pairs for each host), and the first file also covers them on Sapphire and Granite Rapids. For our builds on Emerald Rapids, the cost minus the median time of the call exceeds the estimate by at most 40 µs. On Ice Lake the two disagree. Under flate/same that difference is three to five times the estimate for `small`. Under hash/same with 1.7 ms between calls, the calls themselves are slow and many pairs differ by more than 8%, and the difference is at most 0.4 times the estimate. In the loads named `same`, the probe itself slows down while the sibling thread runs an AWS-LC call, so the fall in those AWS-LC rows is not a fall of the clock. Apart from hash/same, the control's cost on Ice Lake and Emerald Rapids is within 4 µs of its time.

In [loads-beside.csv](results/loads-beside.csv), ECDH and verification are timed in `small`, in ifma128 (`narrow`) and in AWS-LC. The table gives the cost of ECDH in µs on Ice Lake and on the first of two Emerald Rapids hosts, at 1.7 / 4 ms between calls. Standard errors are at most 6 µs, but under hash/same they can be as large as 17 µs.

| | load | P-384: small | ifma128 | AWS-LC | P-521: small | ifma128 | AWS-LC |
|---|---|---|---|---|---|---|---|
| Ice Lake | json/json | 59 / 58 | 101 / 102 | 276 / 276 | 109 / 109 | 183 / 184 | 391 / 391 |
| | json/idle | 36 / 34 | 60 / 60 | 156 / 158 | 99 / 94 | 95 / 96 | 226 / 228 |
| | json/hash | 40 / 44 | 74 / 74 | 187 / 191 | 129 / 127 | 126 / 126 | 278 / 278 |
| | alloc/same | 55 / 56 | 96 / 97 | 272 / 274 | 142 / 138 | 212 / 214 | 381 / 382 |
| | flate/same | 126 / 137 | 100 / 101 | 281 / 282 | 239 / 266 | 191 / 191 | 395 / 395 |
| | hash/same | 117 / 133 | 90 / 75 | 232 / 237 | 180 / 238 | 150 / 176 | 336 / 346 |
| Emerald Rapids | json/json | 56 / 61 | 74 / 76 | 254 / 253 | 82 / 83 | 132 / 133 | 322 / 318 |
| | json/shell | 57 / 61 | 79 / 78 | 262 / 262 | 86 / 92 | 137 / 140 | 319 / 317 |
| | chain/shell | 124 / 235 | 78 / 77 | 261 / 261 | 151 / 265 | 135 / 136 | 318 / 319 |
| | json/tls16000 | 134 / 173 | 75 / 77 | 256 / 254 | 169 / 304 | 134 / 134 | 322 / 323 |
| | tls1400/same | 136 / 212 | 73 / 72 | 277 / 279 | 176 / 304 | 134 / 128 | 331 / 330 |
| | tls16000/same | 128 / 199 | 72 / 74 | 276 / 277 | 170 / 286 | 134 / 131 | 332 / 323 |

Under every load of the table, ECDH and verification in `small` cost the calling thread less than in AWS-LC, by a factor of 1.46 to 5.6 on Ice Lake and 1.06 to 5.8 on Emerald Rapids. For ifma128 the factor is at least 1.78 and 2.26. When the clock falls on Emerald Rapids, `small` costs 1.1 to 3.1 times as much as ifma128 on the first host, and 1.0 to 2.9 times as much on the second.

A fall of the clock also slows the sibling. In the loads named `same` the cost includes this, as each thread bears the calls of the other. A sibling that works and makes no calls has its loss recorded in the column `sibling_us`. Under json/tls16000 on Emerald Rapids, ECDH on P-384 costs the two threads together 213 / 294 µs in `small`, 272 / 271 in AWS-LC and 71 / 71 in ifma128, and ECDH on P-521 costs them 265 / 534 µs in `small`, 314 / 315 in AWS-LC and 131 / 131 in ifma128. At 4 ms between calls the lead over AWS-LC is thus lost. A second host (rows `Emerald Rapids 2`) agrees: at 4 ms its costs are 307 and 523 µs in `small`, 273 and 314 in AWS-LC, and 71 and 129 in ifma128.

Sapphire and Granite Rapids each ran the loads of Emerald Rapids on one busy host. The falls are smaller under TLS records, but they also occur under json/json (on Sapphire Rapids, and on Granite Rapids for P-521) and json/shell, where Emerald Rapids holds its clock. Among TLS records at 4 ms, ECDH has the following costs, with standard errors no larger than 21 µs for the calling thread and 44 µs for both threads. Sums for ifma128 that fall below the time of the call are due to scatter.

| P-384 / P-521, µs | small | ifma128 | AWS-LC | both threads, json/tls16000: small | ifma128 | AWS-LC |
|---|---|---|---|---|---|---|
| Sapphire Rapids | 150 to 169 / 177 to 214 | 79 to 81 / 110 to 144 | 271 to 298 / 330 to 353 | 239 / 279 | 84 / 74 | 297 / 362 |
| Granite Rapids | 116 to 134 / 134 to 149 | 52 to 63 / 93 to 104 | 144 to 163 / 235 to 240 | 214 / 202 | 49 / 95 | 151 / 233 |

At 1.7 ms, ifma128 costs 0.8 to 1.2 times as much as `small` there. In these runs the clock fell by up to 1.9% under `small` on Granite Rapids, and on Sapphire Rapids by up to 3%, or 5.6 to 7.5% on P-521 under chain/shell, where ECDH at 4 ms was level with AWS-LC (435 ± 66 against 406 µs). Beside dash, ifma128 lowers the clock too, and on Granite Rapids it does so only on P-521. ECDH there costs 203 to 215 µs at 4 ms in ifma128, compared with 127 to 134 in `small`. On Sapphire Rapids under json/shell at 1.7 ms, ifma128 costs 116 / 176 µs and `small` costs 95 / 129.

[loads-builds.csv](results/loads-builds.csv) times all five calls in `small` and in a second build.

- *Ice Lake, the [stored orders](../ablations/orders/README.md#orders) against the generator's (`plain`).* On P-384, a call with the stored orders costs 34 to 85 µs more than its median time under flate/same and 16 to 38 µs more under json/flate, but in the generator's order it costs at most 9 µs more: under flate/same, ECDH costs 132 µs with the stored orders and 67 to 68 µs in the generator's order. On P-521 the excess under json/hash is 22 to 69 µs with the stored orders and 4 to 17 µs in the generator's order. The other excesses on P-521 are similar in both orders: 80 to 164 µs under flate/same, 42 to 84 under json/flate and 32 to 49 under json/idle. Under hash/same the two orders cost the same on both curves.
- *Emerald Rapids, P-384, without the fences (`unfenced`).* Verification with per-key tables costs 15 to 21 µs with the fences. Without them it costs 27 to 88 µs under the five loads with TLS records or dash, and the same under json/json. ECDH costs 56 to 69 µs with the fences and 97 to 199 µs without them under json/json and json/shell.

## Method

The time-stamp counter ticks at a constant rate that the core clock does not affect. A probe times 2,000 dependent additions against this counter. If an addition takes one cycle, the result is the core clock, repeatable to about 0.2%. On cores that have a cycle counter, the probe is also compared with it. The counter on AMD cores advances in 10 ns steps, so on those cores the probe runs 8,000 additions, and a random offset of up to half a step in either direction is added to each reading.

A virtual CPU may have an SMT sibling thread on its core, and the reorder buffer is halved while both run. A second probe detects a busy sibling. It places two slow dependency chains far apart, and they overlap only if the buffer can hold both. Samples that this probe flags are discarded.

The wide units are reserved for the stream. Every stream opens with a fence and four no-ops. Without the fence, a mispredicted call or branch could start a 512-bit instruction that lowers the clock even though it never retires. No trial calls into the C library, as its memcpy would keep the units active.

Each experiment shares its name with its files in results/. The digit in rule5, rule4 and similar names is the issue width for which the mixtures were chosen.

| experiment | measures | trial |
|---|---|---|
| levels | the clock and the instruction rate while a stream runs | scalar code for 5 ms, then a stream for 3 ms, then scalar code for 3 ms; clock and rate over time |
| wake | the point at which a unit is powered down, and what keeps it active | 19,200 multiplications timed after a pause, with nothing added, with a 256-bit addition inserted every so often, or with one addition placed before them |
| trace | the slowdown of work after a burst | scalar code for 3.5 ms, then a burst or a call of AWS-LC, then clock readings for 3.2 ms |
| rule5, fine5 (Ice Lake), rule4 (Cascade Lake) | the mixtures that lower the clock | a 17 µs burst of one mixture, starting at the full clock with the unit active |
| deep5, deep4 | the mixtures that take the clock down to the lowest level | as for rule5, fine5 and rule4, but starting from the level of 512-bit code that is not dense (0.94 on Ice Lake, 0.85 on Cascade Lake) |
| dirty | the influence of register bits above 128 | 128-bit multiplications, once with those upper halves clean (after `vzeroupper`) and once with them non-zero |
| reach | how far into a mispredicted path a wide instruction still has an effect | no-ops between a mispredicted return and a 512-bit FMA; with FENCE=1, an `lfence` among them |
| hold | how long the clock stays low after a call | scalar code for 12 ms, then calls separated by a fixed pause, with clock readings through each pause |
| start (start-table) | the time of occasional calls while other cores run dense code | 60 ms of calls separated by a fixed pause |
| line, pause (in `counted`) | as levels and wake, by counters | a stream, a single instruction or a call surrounded by scalar code; the cycles of a stream after pauses of 1 µs to 10 ms |
| together | the clock of all cores while many run the same calls | 10 ms of calls on the working cores between 10 ms of scalar code |
| rows | which instructions are best at the head of a carry chain | cycles of a scalar product of 6 × 6 words under each choice |

Ice Lake and Cascade Lake are measured inside shared virtual machines that provide no counters, except reach and the calls with pauses on Cascade Lake, which ran on bare metal at 3.1 GHz. On both cores, each experiment of the table runs in two to five processes (reach in one). On Cascade Lake the host is busy, trace and rows come from a second host of the same kind, and the wake files lack the series with a 256-bit addition before 512-bit multiplications. In results/ice-lake and results/cascade-lake, levels and trace are stored pooled across processes.

<details><summary>Samples per cell</summary>

| experiment | Ice Lake | Cascade Lake |
|---|---|---|
| levels | 150 or more | 6 to 190, fewest in the first 50 µs |
| wake | 86 to 204 | 5 to 80 |
| trace | 210 to 260 | 32 to 59 |
| mixtures | 180 to 1,600 (dirty: 22 to 40) | 53 to 190 |

</details>

## Running it

    make run NAME=my-machine CORES="1 2 3"      # everything, about 15 minutes; SLOTS=6 for six-wide cores
    bash run.sh results/NAME "0 2 4" 60 levels  # one experiment: directory, cores (one process each), seconds
    EVENTS=01cb ./counted line 2 120 level      # experiment, core, seconds, group of streams or adapters
    python3 show.py NAME levels wake trace rule # summaries
    python3 summary.py pool NAME levels         # joins the files of the processes into levels-pooled.csv; likewise trace
    python3 summary.py table > results/levels.txt; python3 fit.py > results/weights.txt

The loops below run the mixtures for six-wide cores (`make SLOTS=6`), in groups of streams (named sets of mixtures, `mixy6` for example), with or without counters, and then fit them. The last lines time single instructions with counters. In `counted line`, EVENTS names raw counter events in hexadecimal, and the first of these events counts interrupts. ON gives the µs of the stream (0: once), and AFTER gives the µs of the scalar work after it; LEAST_GHZ drops trials that begin below that clock.

    for g in nearx mixy kindy mixz kindz; do EVENTS=01cb,0428,0828 AFTER=1000 LEAST_GHZ=3.85 ./counted line 2 900 ${g}6 > DIR/line-$g.csv; done
    for g in mixx mixy kindy mixz; do GROUP=${g}6 ./clock levels 2 900 > DIR/$g-2.csv; done
    python3 fit_counted.py DIR
    EVENTS=01cb ON=0 AFTER=1000 ./counted line 2 300 single > DIR/line-once.csv      # line-dense: four mixtures (ONLY) of kindy6 kindz6, ON=3000 AFTER=12000
    EVENTS=002c ./counted pause 2 300 level > DIR/pause-streams.csv                  # 002c on AMD; ONLY names the streams to keep
    python3 show_counted.py DIR/line-once.csv

The calls go through [adapters](../README.md), shared objects that let the benchmark program in the directory above call an implementation. NAMES selects builds: the runs alongside a busy thread took `small`, `-unfenced`, `-no-routines`, `-ifma128`, `-ifma256` and `-ifma512` (`small`, `-no-routines` and `-avx2-routines` on Cascade Lake), Zen 3 `small`, `-no-routines`, `-mulx`, `-mulx-routines` and `-portable`, and the Neoverse cores, where `pauses.sh build` and `run` work too, `small` and `-no-routines`.

    make -C .. bench aws-lc.so && ./pauses.sh build && make counted
    COPY=1 FLAGS="-w N" ./pauses.sh run DIR "2 4 6 8 10 12"      # about 16 minutes; N as in ../README.md, or FLAGS=-A on cores with one thread
    ./pauses.sh run DIR "2:66 4:68 6:70 8:72"; BUSY=shell ./pauses.sh run DIR "2:66 4:68 6:70 8:72"      # core:sibling
    make -C .. small-go && GO=1 COPY=1 ./pauses.sh run DIR "0,1 2,3 4,5"
    python3 pauses.py DIR > DIR/pauses.csv; python3 table.py      # table.py fails if the tables above differ from results/
    # pauses-keys.csv: the first three runs without COPY, each with OPS=verify_one NAMES="small small-unfenced", then pauses.py
    ./pauses.sh hold DIR "2 4"
    for p in 384 521; do python3 blank.py ../build/clock/small-p$p.so ../build/blank-p$p.so; done
    GAPS=100,300,500,1000,3000 ./counted hold 2 180 ../build/clock/small-p[35]*.so ../build/blank-p*.so > DIR/hold-blank.csv
    bash loads/run.sh DIR "2:66 4:68 6:70" 8; python3 loads/falls.py "NAME=DIR"      # 8: a spare thread; about 20 minutes; twice for each host (Emerald Rapids: twice each with CURVES=384 and CURVES=521), and NAME=DIR for each, give results/loads.csv
    BESIDE=1 bash loads/run.sh DIR "2:66 4:68 6:70" 8 14 LOAD...; python3 loads/falls.py --all "NAME=DIR"      # twice for each host, the hosts of a row into one DIR, with the six loads of the table: loads-beside.csv
    D=$(mktemp -d); (cd ../../code/small && PLAIN=1 go run ./gen $D); OTHER=plain:$D bash loads/run.sh DIR "2:66 4:68 6:70" 8 14 LOAD...      # likewise loads-builds.csv: Ice Lake, with json/flate in place of alloc/same; the next line, Emerald Rapids
    CURVES=384 OTHER=unfenced:$(realpath ../build/clock/unfenced/asm) bash loads/run.sh DIR "2:66 4:68 6:70" 8 14 LOAD...

Two experiments load many cores and need a dedicated machine:

    A=../build/clock; ./neighbours.sh 2 "$(seq 3 27)" 22 $A/small-p521.so $A/small{,-avx2,-mulx,-mulx-routines}-p521.so ../build/aws-lc.so
    THREADS=1 ./pauses.sh build; OPS=ecdh WORKERS=$(seq -s, 2 2 92) ./counted together 1,47 120 $A/small{,-portable,-ifma128,-ifma256,-avx2,-mulx}-p[35]*.so ../build/aws-lc.so

The programs read large files in the compressed form in which they are stored (`.csv.xz`).

The programs require x86-64 Linux with AVX2, FMA and BMI2 (plus ADX for rows), gcc or clang, Python 3 (with numpy and scipy for the fits), and adapter.h and arch.h from the directory above; blank.py needs objdump, and loads/ needs Go 1.26 with golang.org/x/sys and dash. AVX-512 and IFMA are detected by trying to execute them. Anything that cannot run is skipped with a message. Among the chosen cores, no two may be threads of the same physical core.

| file | what |
|---|---|
| gen.py | writes the streams |
| clock.c | levels, wake, trace, the mixtures and dirty; to time calls with trace, pass as arguments the names of [adapters](../README.md) |
| reach.c, rows.c | the experiments named after them |
| pauses.sh, bits.c, blank.py, pauses.py, table.py | the calls with pauses, the builds for them, the medians over processes, and the tables on this page |
| neighbours.sh | calls on one core while others run dense code |
| loads/ | calls among other loads: the program in Go (with dash), its two adapters, run.sh and falls.py |
| show.py, fit.py | summaries, and the weights that separate the mixtures; each reads results/ via summary.py |
| counted.c | the experiments that use counters or several threads, each described where it starts; its files are read by show_counted.py and fit_counted.py |

Settings in the environment:

- When the machine is busy, the start-up calibration, which measures the full clock and the probes, may fail, or it may never see the core alone and mistake readings taken while the sibling thread is busy for those of an unshared core. Set WINDOW, OVERHEAD and FULL_GHZ to the values a quiet run prints.
- ALONE_SHARE lowers the share of a trial's probes that must find the core unshared for the trial to count in levels and trace (0.8 by default).
- NO_WINDOW=1 disables the second probe, for bare metal whose sibling thread is idle.
- GROUP=mixy6 gives levels another group of streams, and LONGER=2 lengthens trace.

## Prior work

The power-down after about 0.675 ms and the warm-up are described in [Agner Fog's microarchitecture manual](https://www.agner.org/optimize/microarchitecture.pdf). The transitions, the lower issue rate that precedes them and the effect of non-zero upper halves are covered by Travis Downs's avx-turbo and [articles on AVX-512 transitions](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html), the last in footnote 8 of the linked article. Intel's documentation describes the frequency levels as licences, as section 2 of [Gottschlag and Bellosa](https://arxiv.org/abs/1901.04982) sets out. These levels were measured further by Hackenberg, Schöne and co-authors and by Gottschlag and Bellosa. The reorder-buffer probe is modelled on [Henry Wong's measurement](https://blog.stuffedcow.net/2013/05/measuring-rob-capacity/) of that buffer's size.
