# Layouts of [k]P

These comparisons form part of the [ablations](../README.md) of [this note](../../../README.md) and support [chapter 4](../../../writeup/04-variable-base.md#comparison-of-the-layouts). They time ECDH on P-384 in four layouts of variable-base multiplication, which all run on the assembly kernels of the [routine](../../../code/small/MACHINE.md#routines) for [k]P with IFMA in four lanes. On Ice Lake, Granite Rapids and Zen 4, a call takes 9 to 11% longer with four [merged digits](../../../writeup/04-variable-base.md#paired-windows) than with the [run-time comb](../../../writeup/04-variable-base.md#run-time-comb) with four bases, and 12 to 16% longer with a [single table](../../../writeup/04-variable-base.md#single-table-windowed-method). On Sapphire Rapids, where the C and Rust implementations choose this routine, a call takes 6% longer with four merged digits and 8% longer with a single table. The shared method, a comb with six bases, is within 2.5% of the comb with four bases on Ice Lake and Zen 4.

    PROCESSES=12 CORES=0-15 sh run.sh my-machine     # x86-64 Linux with IFMA, gcc and Go; ten minutes; writes ../results/my-machine/shapes.csv
    sh search.sh my-machine             # optional, before it: orders for this core; fifteen minutes

## Layouts on the same kernels

The layouts differ in their bases, the multiples $2^b P$ from which tables are made. A column is the sum of one table entry per base, chosen by an odd digit. The doublings up to the last base run in the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), and those after it run on the chain, between the additions of the columns. In the first four rows below, the count for the plane includes the two steps beyond the last base whose states [the tables use](../../../writeup/04-variable-base.md#parameters), or three such steps for the single table.

The routine in the code has four bases. [routine.patch](routine.patch) turns bases and widths into parameters in a copy of [its generator](../../../code/small/gen/split384.go), and three routines are added by [shapes.go](shapes.go). All four call the same doubling in the plane, the same doubling and addition on the chain and the same products in lanes, and they have the same entry, final [division](../../../writeup/07-inversion.md#division) modulo p and exit around them. The single table has its own program, with 59 products on four lanes, and its own scan.

Entries are times relative to the comb with four bases (comparison *shape-256*, back to back). The layout *two bases* merges two neighbouring digits at $P$ and again at $2^{192}P$, which gives it four tables. The last row is the shared method, a comb with [one sign per base](../../../writeup/04-variable-base.md#one-sign-per-base). It runs in bytecode, with the [handler](../../../code/small/MACHINE.md#bytecode-programs) TWICE doubling in the plane and the handler STEP doubling the accumulator R and adding a column T.

| layout | bases | doublings: plane, chain | additions on the chain | Ice Lake | Sapphire Rapids | Granite Rapids | Zen 4 | Zen 5 |
|---|---|---|--:|--:|--:|--:|--:|--:|
| four bases | 1, 2^96, 2^192, 2^288 | 290, 92 | 23 | 1 | 1 | 1 | 1 | 1 |
| two bases | 1, 16, 2^192, 2^196 | 198, 184 | 23 | 1.03 | 1.02 | 1.03 | 1.04 | 1.06 |
| four merged digits | 1, 16, 256, 4096 | 14, 368 | 23 | 1.09 | 1.06 | 1.10 | 1.11 | 1.19 |
| one table of 32, six-bit windows | 1 | 3, 378 | 63 | 1.12 | 1.08 | 1.14 | 1.16 | 1.26 |
| six bases | 1, 2^64, …, 2^320 | 320, in 64 steps 2R + T | | 0.98 | 1.13 | 1.07 | 1.02 | 0.78 |

In shapes.csv, the rows *phases* divide a call at time stamps ([stamps.py](stamps.py)) into the run in the plane together with the entry into it, the work in lanes, the lookups of the single table, the chain, and the rest. The rows *steps* give the cycles of one step, obtained either from differences of phases ([rows.py](rows.py)) or by timing the step in a separate loop. [prices.py](prices.py) derives from these rows the costs for [the model of digit widths](../../../writeup/arguments/shapes/chain_shapes.py), and the model is run on the costs of each core.

| cycles | Ice Lake | Sapphire Rapids | Granite Rapids | Zen 4 | Zen 5 |
|---|--:|--:|--:|--:|--:|
| doubling in the plane | 186 | 230 | 191 | 179 | 181 |
| doubling on the chain | 224 | 258 | 232 | 221 | 255 |
| addition on the chain | 523 | 391 | 365 | 373 | 400 |
| addition in a loop of its own, no fences | 371 | 383 | 363 | 357 | 389 |

## Routines against the shared method

The comparison *designs* runs the other routines for [k]P on x86-64 on all five cores (avx2 on AMD's only), whether chosen there or not. An entry is the time of ECDH with the shared method over its time with the routine, in the same backend. These are two designs, which differ in representation and formulas as well as in layout.

| routine | Ice Lake | Sapphire Rapids | Granite Rapids | Zen 4 | Zen 5 |
|---|--:|--:|--:|--:|--:|
| P-521, paired windows, ifma | 0.96 | 1.18 | 1.08 | 1.03 | 0.72 |
| P-521, paired windows, avx2 |  |  |  | 1.35 | 1.35 |
| P-384, one table, mulx | 1.18 | 1.19 | 1.20 | 1.21 | 1.29 |
| P-521, one table, mulx | 1.15 | 1.10 | 1.11 | 1.15 | 1.11 |

## Tests and timing

For each layout, the generator checks that, for all signs of the digits, none of the additions before the last fails. It also finds the only scalar for which the last addition meets equal points, and a doubling is selected for that scalar. [shapes.c](shapes.c) compares both coordinates of the result of every routine with those of the portable code on 2,072 scalars that include the four exceptional ones, the scalars 1 to 32, and n minus each of them. As a control, all four layouts must fail when nothing is done for the exceptional scalars. The added routines are tested, not proved.

The forms are timed in rotation ([turns.h](../turns.h)). Each is timed after 3 ms of repeated calls of that same form, so that it runs at the clock that its own calls cause. Rows are medians over twelve processes (nine for mulx on P-384 on Zen 4), and ratios are formed from times. The spread is up to 0.05 in the tables above and up to 0.45 in the cold rows of the files.

## Limits

- A single order of instructions is used on all cores. Orders searched for five minutes per kernel on each core ([search.sh](search.sh), [orders](orders/); comparisons ending in *-searched*) change the ratios by at most about 0.02.
- On Ice Lake, Granite Rapids and Zen 4, a doubling on the chain takes 1.20 to 1.24 times as long as one in the plane, whereas [test kernels](../vector/README.md) of the same formulas give 1.15 to 1.17. With such kernels, the gains of the comb over merged digits would be smaller by an estimated quarter, and those over one table by a fifth.
- On Ice Lake, an addition between doublings takes 523 cycles (485 with the single table), compared with 371 in a separate loop. The two kernels together have 2,000 instructions, and we infer that they overflow the cache of decoded instructions on Ice Lake ([chapter 11](../../../writeup/11-machine.md)). The three layouts with four tables also run at a clock about 2% lower on this core, so the single table takes 5% more cycles than merged digits but only 3% more time.
- On Sapphire Rapids, all forms in ifma run with [fences](../../../code/small/MACHINE.md#settings-by-core). On Granite Rapids only the shared method runs with them; without them it takes 1.00 times as long as four bases. On Zen 5 the shared method works in 512-bit registers, but the routines do not.
- All calls are back to back on an unshared core. The added routines reuse the prefetches of the routine with four bases without adjusting them. The added routines are timed warm only, while *designs* also has cold rows.
