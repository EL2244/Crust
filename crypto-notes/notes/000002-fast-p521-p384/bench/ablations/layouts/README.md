# Comb layouts and phases

This experiment, one of the [ablations](../README.md) of [this note](../../../README.md), breaks down key generation in the [C implementation](../../../code/small/C.md), mostly without [routines](../../../code/small/MACHINE.md#routines). It examines where the time of key generation goes, what [batched table scans](../../../writeup/05-fixed-base.md#batched-table-scans) gain, and how that time depends on the layout of the comb. It supports chapters [5](../../../writeup/05-fixed-base.md) and [7](../../../writeup/07-inversion.md#share-of-a-scalar-multiplication).

- Lanes shorten the sums but not the serial part. [Column steps](../../../writeup/04-variable-base.md#one-sign-per-base) and inversion take 16 to 24% of a call in the scalar [backend](../../../code/small/MACHINE.md#backends) mulx. They take 26 to 33% in four lanes of ifma and 27 to 42% in eight lanes.
- With the usual masked lookups in place of batched scans, at their best table size, a call takes 1.11 to 1.22 times as long in mulx. The factor is 1.23 to 1.35 in four lanes and 1.31 to 1.45 in eight lanes.
- Tables of 6 to 12 KiB make a [warm](../../README.md#scenarios) call 1.2 to 1.5 times as long. Tables larger than those in use gain at most 6% (12% in avx2 on P-384) and mostly do worse when they come from memory (*cold-mem*).

<!-- -->

    CORES=0-7 sh run.sh my-machine      # x86-64 Linux, gcc; half an hour; writes ../results/my-machine/layouts.csv
    sh run.sh my-machine check          # the layouts through the layout checker; seconds

## Results

Entries are ranges over [Ice Lake](../results/ice-lake/layouts.csv), [Granite Rapids](../results/granite-rapids/layouts.csv), [Zen 4](../results/zen-4/layouts.csv) and [Zen 5](../results/zen-5/layouts.csv), with P-384 before the semicolon and P-521 after it; a dash stands for a routine that does not exist. The [backend](../../../code/small/MACHINE.md#backends) ifma runs in four lanes (rows *ifma-4*) and in eight lanes (rows *ifma-8*) on every core. Detection chooses eight lanes on Zen 5 and, for P-521, on Granite Rapids. On the Intel cores, the column steps are done in 256 bits in both cases. The files also cover avx2 and ifma128. The phases and forms are defined under [Comparisons](#comparisons), and a layout is written as columns × tables.

The first table gives shares of a warm call.

| phase | portable | mulx | ifma, four lanes | ifma, eight lanes |
|---|---|---|---|---|
| scans | 14 to 17%; 15 to 19% | 11 to 14%; 8 to 10% | 8 to 11%; 9 to 11% | 5 to 9%; 8 to 11% |
| trees | 46 to 50%; 46 to 49% | 62 to 67%; 62 to 67% | 44 to 49%; 51 to 56% | 36 to 44%; 43 to 53% |
| column steps | 21 to 23%; 22 to 24% | 7 to 8%; 13 to 14% | 15 to 17%; 12 to 14% | 16 to 23%; 13 to 19% |
| inversion | 9 to 10%; 9 to 10% | 8 to 12%; 7 to 11% | 14 to 18%; 12 to 15% | 16 to 22%; 13 to 16% |
| clearing | 0.8 to 1.2%; 0.5 to 0.8% | 1.4 to 2.2%; 0.6 to 1.4% | 1.7 to 2.9%; 1.2 to 2.0% | 2.0 to 4.8%; 1.4 to 2.9% |
| rest | 3%; 3% | 3 to 4%; 3 to 4% | 8 to 11%; 7 to 9% | 11 to 12%; 10 to 12% |
| inversion, in calls with a routine |  | 10 to 15%; – | 17 to 20%; 12 to 15% | –; 15 to 19% |
| clearing, in calls with a routine |  | 2.5 to 3.8%; – | 4.2 to 8.4%; 2.6 to 5.8% | –; 4.4 to 8.3% |

In ECDH the inversion takes 1.3 to 4.0% of the call across all backends and routines.

In the second table, each time is divided by the time of the unmodified call, except in the three rows on joining the columns, from *sums that begin at 2P* on, where it is divided by the time of the call that joins its columns by steps from the top column. Calls are warm unless stated otherwise.

| form | portable | mulx | ifma, four lanes | ifma, eight lanes |
|---|---|---|---|---|
| one lookup in a pass |  | 1.20 to 1.25; 1.16 to 1.21 | 1.17 to 1.24; 1.18 to 1.25 | 1.21 to 1.35; 1.23 to 1.37 |
| masked lookups, at their best layout |  | 1.11 to 1.14; 1.16 to 1.22 | 1.23 to 1.28; 1.32 to 1.35 | 1.31 to 1.37; 1.36 to 1.45 |
| the same from memory, at the best layout there |  | 0.99 to 1.10; 1.15 to 1.17 | 1.12 to 1.18; 1.09 to 1.18 | 1.07 to 1.20; 1.12 to 1.20 |
| sums that begin at 2P | 1.02; 1.01 to 1.02 | 1.02 to 1.03; 1.02 | 1.02 to 1.03; 1.01 to 1.02 | 1.02 to 1.03; 1.01 to 1.02 |
| doubling as two sums | 0.99; 0.99 to 1.00 | 1.02; 1.03 | 1.27 to 1.32; 1.22 to 1.27 | 1.29 to 1.62; 1.24 to 1.32 |
| the same, with the parabola in bytecode too |  | 1.00; 1.00 | 1.02 to 1.04; 0.97 to 0.99 | 1.03 to 1.05; 0.98 to 0.99 |
| *layout in use* | 4 × 16, 48 KiB; 6 × 15, 61 KiB | 4 × 14, 81 KiB; 8 × 10, 72 KiB | 8 × 8, 36 KiB; 8 × 11, 61 KiB | 8 × 8, 36 KiB; 8 × 11, 61 KiB |
| best layout of 6 to 12 KiB | 1.19 to 1.23; 1.32 to 1.35 | 1.22 to 1.28; 1.39 to 1.42 | 1.20 to 1.23; 1.31 to 1.37 | 1.23 to 1.25; 1.31 to 1.47 |
| best layout of 24 to 33 KiB | 1.06 to 1.07; 1.07 to 1.08 | 1.09 to 1.12; 1.10 to 1.11 | 1.02; 1.07 to 1.09 | 1.02 to 1.04; 1.07 to 1.11 |
| the same, from memory | 1.00 to 1.07; 1.03 to 1.07 | 0.92 to 1.08; 0.98 to 1.05 | 0.99 to 1.00; 0.97 to 1.02 | 0.99 to 1.04; 1.00 to 1.01 |
| fastest layout | 0.98 to 1.00; 0.96 to 0.99 | 1.00; 0.94 to 0.97 | 0.94 to 0.99; 0.98 to 0.99 | 0.99 to 1.00; 0.95 to 1.00 |
| its tables, KiB | 48 to 78; 112 | 81; 144 to 198 | 88 to 108; 88 | 36 to 56; 61 to 132 |
| the same, from memory | 1.00 to 1.06; 0.99 to 1.04 | 1.00; 1.04 to 1.10 | 1.06 to 1.30; 1.04 to 1.06 | 1.00 to 1.12; 1.00 to 1.18 |

On the layouts 8 × 8 and 12 × 8, where the parabola fills the lanes of the trees, two sums cost more. In four lanes they take 1.61 to 1.96 times as long, or 1.03 to 1.17 times as long when the parabola is also in bytecode.

In avx2 on P-384, timed on Zen 4 and Zen 5, the layout 4 × 14 (108 KiB) takes 0.88 to 0.90 of the time of the layout in use (8 × 8, 36 KiB); from memory it takes 1.11 to 1.23 times as long.

## Comparisons

| comparison | what is timed |
|---|---|
| *phases*, *routine phases* | the [bytecode program](../../../code/small/MACHINE.md#bytecode-programs) of the call, truncated; a phase is the difference of two such programs ([phases.py](phases.py)), and `ratio` is its share. *scans* includes the digits, *clearing* is the clearing of registers, numbers and stack at the end, *rest* is set-up, the scalar, conversion and output, and in ECDH *table* is everything that precedes the work on the key. In portable, *steps* (the row *column steps*) is the joining by two sums, which includes the last two levels of the trees. Each [routine](../../../code/small/MACHINE.md#routines) runs on all four cores, even where detection does not choose it |
| *passes* | one instruction SCAN, the batched scan, for each lookup, so each pass of its handler covers one lookup, with the other lanes idle |
| *masks* | the usual lookup, a masked pass over whole entries in vectors of 256 bits (512 bits with eight lanes), under all layouts of *size* that end in column steps. These lookups run between two parts of the program, so the base, which keeps SCAN, also runs in two parts |
| *joins*, *joins in bytecode* | the P-384 columns of 4 × 16 and 8 × 8 and the P-521 columns of 6 × 15 and 12 × 8, joined by steps [through a parabola](../../../writeup/03-addition.md#addition-through-a-parabola) from the top column (*top*, the base) or [from 2P](../../../writeup/06-exceptions.md#starting-from-2p) (*start*), or by [doubling as two sums](../../../writeup/03-addition.md#doubling-as-two-sums) (*sums*). The parabola has the handler STEP in assembly, whereas two sums have none. The second comparison therefore writes all forms without the instructions STEP and CHORD (the end of a level of additions). The table shows 4 × 16 and 6 × 15, whose six columns leave lanes idle in all three forms |
| *size* | other layouts (columns × tables) with three to eight teeth in each table, warm and in the two cold [scenarios](../../README.md#scenarios); *cold-mem* flushes the tables and the work area too |

All comparisons other than *routine phases* run without routines.

## Tests and limits

[layouts.c](layouts.c) compares every whole form with the portable code on 32 scalars, including 16 at the ends of the range, and, as a control, a wrong constant in the recoding of the scalar has to give wrong results. It admits only layouts that meet the conditions at the heads of [curve.c](../../../code/small/c/curve.c) and [layouts.c](../../../code/small/c/layouts.c), and it runs their programs under [the reader of the tests](../../../code/small/tests/follow.h), which checks the interpreter's bounds; its conditions on the size of tables are waived here. The untrusted [Python version](../../../proofs/tools-schedule/SCHEDULE.md) of the layout checker finds no exceptional scalar in the 159 layouts that begin at the top column or use two sums.

[turns.h](../turns.h) times the forms alternately. Rows are medians over nine processes (five on Granite Rapids).

- The masked lookups are compiled C, and each entry is then moved into its lane limb by limb.
- SCAN is specified for up to 64 entries. This program's comparison shows that tables of 128 entries are read correctly in portable and ifma, and in mulx on P-521. The limit in avx2, and in mulx on P-384, is 64. In *size* and *masks*, backends with lanes take columns in multiples of four, and layouts for which the interpreter has no room are left out.
- On Ice Lake eight lanes lower the clock by a fifth, so the ratios and shares refer to times.
- Backends are timed one after the other, so on Granite Rapids, where the clock moved between 3.5 and 3.9 GHz, their times can be compared to within about 5%. On P-384, the routines in mulx ran at 3.3 GHz on Ice Lake and the programs ran at 3.5 GHz; on Zen 5, the routines for ECDH in mulx, the routines for key generation in four lanes and the phases of ECDH in eight lanes ran at about 3.8 GHz, and the rest ran at 4.3 to 4.4 GHz. These rows can be compared with the others in cycles. On Granite Rapids, two sums in eight lanes on P-384 scatter by a quarter.
- Cold rows scatter between processes by 4 to 6% at the median, and a tenth of them scatter by 8 to 14% or more. Phases below 1% of a call, such as clearing in ECDH, lie within the scatter.
