# Instruction orders and settings by core

This program times whole calls of [the C implementation](../../../code/small/C.md) on P-384 and P-521 under two changes: its assembly without the [stored instruction orders](../../../code/small/gen/README.md#orders), and the [settings](../../../code/small/MACHINE.md#settings-by-core) and [routines](../../../code/small/MACHINE.md#routines) of another core. Without the stored orders, calls take 1.00 to 1.09 times as long on six x86-64 cores and 1.25 to 1.50 times as long on Neoverse V2. The settings of another core with IFMA change the time of ECDH on Ice Lake, Granite Rapids and Zen 4 by a factor of 0.94 to 1.18 among the designs in four lanes, and by up to 1.83 with those for Zen 5, whose loops of doublings and column steps run in 512 bits. It is one of the [ablations](../README.md) of [this note](../../../README.md), and [chapter 12](../../../writeup/12-search-measure.md) discusses its results.

    CORES=0-7 sh run.sh my-machine   # Linux on x86-64 or AArch64; ten minutes; writes ../results/my-machine/orders.csv

## Orders

The comparison *orders* pairs the assembly that `PLAIN=1 go run ./gen` writes with the stored files. Both use the same formulas, limbs, tables and programs. For P-384 / P-521, the table gives the time in the generator's order divided by the time in the stored orders. In these measurements, detection chooses the [backend](../../../code/small/MACHINE.md#backends) and the routines, and the [fences](../../../code/small/MACHINE.md#settings-by-core) that settings can switch are turned off.

| core | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| [Cascade Lake](../results/cascade-lake/orders.csv) | 1.03 / 1.05 | 1.08 / 1.00 | 1.02 / 1.04 | 1.07 / 1.01 |
| [Ice Lake](../results/ice-lake/orders.csv) | 1.05 / 1.03 | 1.08 / 1.04 | 1.04 / 1.03 | 1.08 / 1.04 |
| [Granite Rapids](../results/granite-rapids/orders.csv) | 1.03 / 1.02 | 1.09 / 1.01 | 1.06 / 1.04 | 1.08 / 1.01 |
| [Zen 3](../results/zen-3/orders.csv) | 1.04 / 1.06 | 1.05 / 1.07 | 1.04 / 1.06 | 1.05 / 1.07 |
| [Zen 4](../results/zen-4/orders.csv) | 1.07 / 1.02 | 1.07 / 1.05 | 1.07 / 1.02 | 1.07 / 1.05 |
| [Zen 5](../results/zen-5/orders.csv) | 1.04 / 1.02 | 1.08 / 1.09 | 1.03 / 1.02 | 1.08 / 1.08 |
| [Neoverse V2](../results/neoverse-v2/orders.csv) | 1.46 / 1.27 | 1.47 / 1.50 | 1.40 / 1.25 | 1.47 / 1.49 |

The comparison measures different things on the two architectures.

- On x86-64 the change removes the orders found by timing and the registers chosen for them. The arrangement that the generator itself produces is left in place, including its list scheduling of the routine for [k]P on P-384 with IFMA and of the doublings and column steps in 512 bits ([cycles.go](../../../code/small/gen/cycles.go), [halves.go](../../../code/small/gen/halves.go)). The ratios over all cores, counting the routines, are 0.99 to 1.08 in mulx, 0.97 to 1.07 in avx2 and 0.99 to 1.09 in ifma and ifma128, with the exception of the case below.
- On AArch64 the change goes further and removes list scheduling, and the parts of a product follow one another. The ratios are 1.12 to 1.70 in neon, words and sve without routines and 1.00 to 1.47 in the routines, among which the routine for [k]P on P-384 in general registers keeps its order.

These are times of calls back to back. The stored orders can [cost more than they save](../../clock/README.md#calls-among-other-loads) on Ice Lake in calls that run among other work.

An order can also do harm on a core that it was not meant for. In the orders stored for Zen 5 on P-384 in 512 bits, the doubling has 320 moves of a register to itself next to 398 instructions. On Zen 5, the doubling and the column step in 512 bits do most of ECDH, and together the stored orders save 7% of it. Forcing these two pieces on Ice Lake and Granite Rapids makes ECDH take 1.5 times as long as in the generator's order. The orders for P-521 have no such moves, and the rows *ifma wide*, which force the 512-bit pieces, show no such loss with those orders.

## Settings of other cores

The comparison *cores* passes the [CPU feature word](../../../code/small/C.md#choosing-the-backend) that detection yields on another core to `fastp_init`. Changing the CPU feature word changes the routines, the fences, the register widths and the code that a routine for [k]G loads ahead of use. The table gives each time relative to the time with the core's own settings, with key generation before the semicolon and ECDH after it, each for P-384 / P-521.

| settings of | on Ice Lake | on Granite Rapids | on Zen 4 | on Zen 5 |
|---|---|---|---|---|
| Ice Lake |  | 1.00 / 1.12; 0.94 / 1.07 | 0.97 / 1.00; 1.00 / 1.00 | 1.09 / 1.59; 1.28 / 1.42 |
| Sapphire Rapids | 1.00 / 1.09; 1.17 / 1.14 | 1.00 / 1.16; 1.09 / 1.11 | 0.97 / 1.11; 1.18 / 1.10 | 1.09 / 1.82; 1.52 / 1.58 |
| Emerald Rapids | 1.20 / 1.09; 1.06 / 1.04 | 1.04 / 1.16; 1.00 / 1.00 | 1.13 / 1.11; 1.06 / 0.98 | 0.99 / 1.82; 1.36 / 1.41 |
| Granite Rapids | 1.00 / 1.02; 1.06 / 1.04 |  | 0.97 / 0.95; 1.06 / 0.97 | 1.09 / 1.16; 1.36 / 1.38 |
| Zen 4 | 1.01 / 1.00; 1.00 / 1.00 | 1.03 / 1.12; 0.94 / 1.07 |  | 1.11 / 1.58; 1.28 / 1.42 |
| Zen 5 | 1.23 / 0.91; 1.83 / 1.11 | 1.07 / 0.94; 1.46 / 1.09 | 1.13 / 0.92; 1.27 / 1.22 |  |

Among cores without IFMA, the settings of Cascade Lake (mulx) raise the time on Zen 3 by a factor of 1.11 to 1.69. The settings of Zen 3 (avx2) raise the time on Cascade Lake by a factor of 1.37 to 1.59 in key generation, ECDH and signing on P-384, but lower it to 0.94 of its value in verification and to 0.90 to 0.93 of its value on P-521. The settings of Neoverse V1 and N3 and of Apple's cores make ECDH on Neoverse V2 take 1.12 to 1.45 times as long.

Here a core's own settings are not always the quickest. ECDH on P-384 on Granite Rapids, for example, takes 0.94 of the time without that core's fences, and on the other three cores with IFMA the routine in eight lanes for Zen 5 takes 0.91 to 0.94 of the time in key generation on P-521. On Neoverse V2, key generation on P-384 takes 0.95 of the time with the settings of Apple's cores, which run the same routine without loading its code ahead. The settings were chosen not only for back-to-back calls. They also weigh what wide or dense code costs the work after a call, and calls from cold caches, which these timings do not show ([chapter 11](../../../writeup/11-machine.md)).

The rows *without routines* clear `FASTP_TUNED`, which leaves all the work to the bytecode programs. For P-384 / P-521, the table gives their times relative to the times with the core's own settings.

| core | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| Cascade Lake | 1.23 / 1.00 | 1.31 / 1.17 | 1.19 / 1.00 | 1.27 / 1.13 |
| Ice Lake | 1.14 / 1.00 | 1.00 / 1.00 | 1.10 / 1.00 | 1.00 / 1.00 |
| Granite Rapids | 1.16 / 1.00 | 1.00 / 1.08 | 1.11 / 1.00 | 1.00 / 1.04 |
| Zen 3 | 1.00 / 1.00 | 1.00 / 1.32 | 1.00 / 1.00 | 1.46 / 1.26 |
| Zen 4 | 1.18 / 1.00 | 1.00 / 1.00 | 1.14 / 1.00 | 1.00 / 1.00 |
| Zen 5 | 1.00 / 1.17 | 1.00 / 1.00 | 1.00 / 1.14 | 1.00 / 1.00 |
| Neoverse V2 | 1.14 / 1.10 | 1.16 / 1.00 | 1.11 / 1.08 | 1.12 / 1.00 |

## Tests and timing

Three copies of the implementation are linked into [orders.c](orders.c) by [run.sh](run.sh): the stored assembly, the same assembly again under other names, and the generator's order. Every form is compared with the portable code on 64 inputs for each call, and verification must refuse each signature when it is given another digest. For a control, some additions in the third copy are spoilt, and every form of that copy must then fail on all inputs.

The forms are timed in rotation through [turns.h](../turns.h), in blocks of eight calls after 3 ms of the same call, so that each form runs at the clock that it causes. Each row gives medians over nine processes. The second copy takes 0.986 to 1.004 of the time of the first, which shows the effect of a single other placement. Between processes, a ratio spans less than 0.05 in most rows and up to 0.25 (column `spread`).

## Limits

- One fence, in the routine for [k]P on P-384 with IFMA, is part of a stored order, so *orders* switches off the fences for Sapphire, Emerald and Granite Rapids in all three copies, whereas *cores* leaves them on.
- The routines on P-521 in general registers still use five [stored orders](../../../code/small/gen/README.md#orders) of whole products under `PLAIN=1`.
- In the rows for AArch64, *pairs* is the setting `FASTP_PAIRS`, under which P-384 uses words and P-521 uses neon with products in general registers.
- For each core, one host was timed.
