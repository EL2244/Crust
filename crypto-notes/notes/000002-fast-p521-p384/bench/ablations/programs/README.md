# Formulas in whole calls

This program measures what trees of additions, doubling as two sums and the slope plane contribute to complete calls of [the C implementation](../../../code/small/C.md) on P-384 and P-521. On Ice Lake, Granite Rapids and Zen 4, key generation takes 15 to 23% longer when mixed Jacobian additions replace trees, in the three backends below ([10 to 23%](#limits) if trees have no assembly of their own). On a comb of four tables in scalar code, replacing levels and two sums with Jacobian doublings and additions makes it 17 to 34% longer. When Jacobian doublings replace the slope plane, with both running as bytecode, ECDH takes 28 to 32% longer with IFMA (an [upper figure](#limits)) and 2 to 7% longer with mulx.

The program is one of the [ablations](../README.md) of [this note](../../../README.md). Because the C implementation runs its curve arithmetic as [bytecode programs](../../../code/small/MACHINE.md#bytecode-programs), one step of a call can be exchanged while the interpreter, the tables and every other step remain unchanged. The programs that replace a step are in [sums.h](sums.h) and [bases.h](bases.h), and [programs.c](programs.c) installs, tests and times them. No [routine](../../../code/small/MACHINE.md#routines) runs. *The code* denotes the C implementation with no step exchanged.

    CORES="2 4 6" sh run.sh my-machine   # x86-64 Linux; minutes; writes ../results/my-machine/programs.csv

## Results

Each entry is the time of a warm call in the form of the row over its time in the form named at the head of the table, given as a range over [Ice Lake](../results/ice-lake/programs.csv), [Granite Rapids](../results/granite-rapids/programs.csv) and [Zen 4](../results/zen-4/programs.csv), in three [backends](../../../code/small/MACHINE.md#backends): ifma, which works on four elements in parallel in vector lanes (eight elements in key generation on P-521 on Granite Rapids); mulx, which forms products in general registers; and portable C. A *handler* is the assembly for one instruction of the interpreter, and three of them appear in the rows: CHORD ends a level of a tree, STEP runs the column steps R ← 2R + T and TWICE doubles (a function in the portable C). *In nine* denotes [sequential additions](../../../writeup/03-addition.md#sequential-additions) in nine multiplications. The section on [forms](#forms) describes what each row runs.

| key generation, over trees | ifma, P-384 | ifma, P-521 | mulx, P-384 | mulx, P-521 | portable, P-384 | portable, P-521 |
|---|---|---|---|---|---|---|
| sequential additions in nine | 1.12 to 1.13 | 1.09 | 1.07 to 1.09 | 1.06 | 1.07 to 1.08 | 1.07 to 1.08 |
| XYZZ additions | 1.15 to 1.16 | 1.13 to 1.14 | 1.13 to 1.16 | 1.12 to 1.13 | 1.12 to 1.14 | 1.11 to 1.12 |
| mixed Jacobian additions | 1.20 to 1.22 | 1.17 to 1.20 | 1.20 to 1.23 | 1.17 to 1.18 | 1.20 to 1.22 | 1.15 to 1.17 |
| trees without the handler CHORD | 1.05 to 1.06 | 1.06 to 1.08 |  |  |  |  |

| key generation, over two sums on four tables (39 a column) | multiplications a column | mulx, P-384 | mulx, P-521 | portable, P-384 | portable, P-521 |
|---|---|---|---|---|---|
| doubling in the level | 40 | 1.03 | 1.03 to 1.04 | 1.03 to 1.04 | 1.02 |
| doubling, then a tree | 41 | 1.03 to 1.04 | 1.03 to 1.05 | 1.03 | 1.01 to 1.03 |
| tree, then a step through a parabola | 42 | 1.03 to 1.05 | 1.02 to 1.03 | 1.02 to 1.03 | 1.02 to 1.04 |
| the same with the handler STEP | 42 | 0.95 to 0.96 | 0.92 to 0.94 |  |  |
| doubling, sequential additions in nine | 46 | 1.11 to 1.13 | 1.15 to 1.19 | 1.07 to 1.10 | 1.08 to 1.10 |
| doubling, XYZZ additions | 49 | 1.15 to 1.18 | 1.20 to 1.23 | 1.11 to 1.13 | 1.13 to 1.14 |
| doubling, mixed Jacobian additions | 52 | 1.24 to 1.27 | 1.27 to 1.34 | 1.20 to 1.22 | 1.17 to 1.18 |
| five tables, three-point addition and two sums | 47 | 0.97 | 0.97 to 0.98 | 0.97 | 0.98 |
| five tables, tree and parabola | 53 | 1.01 to 1.03 | 1.00 to 1.02 | 1.01 to 1.02 | 1.01 to 1.03 |
| eight tables, one level and two sums | 70 | 0.95 | 0.94 to 0.96 | 0.90 to 0.91 | 0.91 to 0.94 |

| ECDH, over the slope plane in bytecode | ifma, P-384 | ifma, P-521 | mulx, P-384 | mulx, P-521 | portable, P-384 | portable, P-521 |
|---|---|---|---|---|---|---|
| Jacobian doublings | 1.28 to 1.31 | 1.28 to 1.32 | 1.06 to 1.07 | 1.02 to 1.05 | 1.05 to 1.10 | 1.03 to 1.04 |
| tangent doublings, 4M + 4S | 1.25 to 1.27 | 1.26 to 1.27 | 1.04 to 1.05 | 1.01 | 1.04 to 1.08 | 1.00 to 1.02 |
| tangent doublings, 4M + 3S |  |  | 1.02 to 1.04 | 0.98 to 0.99 | 1.03 to 1.09 | 0.97 to 1.00 |
| slope plane in the handler TWICE (the code) | 0.57 to 0.64 | 0.60 to 0.62 | 0.87 to 0.90 | 0.81 to 0.83 | 0.92 to 0.95 | 0.92 to 0.94 |

- XYZZ additions make key generation 3 to 6% longer than additions in nine.
- From memory (`cold-mem`, which also flushes the work area), the gain from trees is smaller. Jacobian additions then take 4 to 19% longer, and additions in nine take from 4% less to 6% longer.
- A true doubling in a level or before a tree takes 1 to 5% longer than two sums, and the parabola takes 2 to 5% longer when both run as bytecode. With its handler STEP, the parabola is the faster.
- Five tables with a [three-point addition](../../../writeup/03-addition.md#addition-through-a-parabola) take 2 to 3% less time than four tables with two sums and use a quarter more memory. From memory, the difference between the two is within the spread. On the same five tables, trees and the parabola take 4 to 6% longer than the three-point form. Eight smaller tables occupying the memory of the four take 2 to 8% less time than the five; they need more multiplications but shorter scans.
- Zen 5, on which ifma has eight lanes, gives similar ratios, except as follows. ECDH in ifma gives 1.37 on P-384 and 1.34 on P-521 with Jacobian doublings, 1.31 with tangent doublings, and 0.51 on P-384 and 0.48 on P-521 with the handler TWICE. The forms on four tables that add in sequence give up to 1.38 in mulx on P-521.

The files also have calls in the two cold [scenarios](../../README.md#scenarios), avx2 on AMD's cores and [Zen 5](../results/zen-5/programs.csv). The column `spread` is the range over processes. The column `how` lists the comb's columns and the multiplications of each call of key generation. The multiplications of one column are obtained by dividing the difference in multiplications between the two curves by the difference in their numbers of columns.

## Forms

**Sums of [k]G** (comparison *sums*). The code adds the table entries of each column in [a tree over common denominators](../../../writeup/03-addition.md#levels-and-trees). The other forms add them table by table, processing all columns together, which fills the lanes of ifma. After a first addition of two affine points, each one costs 8M + 3S (Jacobian), 8M + 2S (XYZZ) or [7M + 2S](../../../writeup/03-addition.md#sequential-additions), and the last also brings the columns over one denominator. Digits, scans, column steps and the inversion are shared. The layouts are the ones the code uses, except in the portable C: its own layout joins columns by two sums, so the comparison substitutes the layout of [`FASTP_COMB_TOP`](../../../code/small/C.md#other-methods-and-layouts), which joins them by column steps.

**Columns of four** (comparison *columns*). The baseline is the layout `FASTP_COMB_FOURS`, which has four tables of 64 entries, with 14 columns on P-384 and 19 on P-521, and joins the columns by [doubling as two sums](../../../writeup/03-addition.md#doubling-as-two-sums). The forms with a true doubling follow the standard formulas and the catalogue's columns with [40](../../../formulas/catalogue/common/column-4-level-doubling-40.formula), [41](../../../formulas/catalogue/common/column-4-doubling-tree-41.formula) and [46](../../../formulas/catalogue/addition/chain-column-4-36m10s.formula) multiplications. The parabola is the code's own step, [starting from 2P](../../../writeup/06-exceptions.md#starting-from-2p), and comes after the trees have been brought over one denominator. Five tables of 64 entries have 11 or 15 columns, in which [one parabola](../../../formulas/catalogue/addition/three-points-onto-6m1s4d.formula) adds three entries at the scale of the level. Eight tables of 32 have 8 or 11 columns.

**Bases of [k]P** (comparison *bases*). ECDH computes the six bases of its [comb](../../../writeup/04-variable-base.md#one-sign-per-base) with 320 doublings on P-384 and 435 on P-521. The code does them through the handler TWICE in the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), in two rounds of four multiplications. No other doubling has a handler, so every form, even the slope plane, is compared as a bytecode loop with its own entry and exit. The Jacobian doubling for a = −3 costs 4M + 4S and computes Z² one round early, which leaves three rounds. [Tangent coordinates](../../../writeup/02-doubling.md#tangent-coordinates) need the same three. In lanes each round is one instruction, and sums and moves take seven or eight; the seven-multiplication form saves no round there and is timed in scalar code only.

In addition, the files have one doubling of each form in a loop (*doubling*), an inversion modulo p and one multiplication in a run of 64 elements (*instruction*).

## Tests and timing

Every form is compared with the code in each backend that the processor runs, on 2,016 scalars of which 16 are at the ends of the range. As a control, one difference in each form of sums.h and bases.h becomes a sum, and the comparison is required to fail. The [reader of programs](../../../code/small/tests/follow.h) in the code's tests checks the interpreter's bounds, and it checks that no element is left holding a secret. The forms are tested, not proved.

Additions within a column, two sums and the parabola meet no exceptional case, as argued in [curve.c](../../../code/small/c/curve.c) and [layouts.c](../../../code/small/c/layouts.c). The operands within a column are sums over disjoint teeth, and this also rules out three entries being equal or on one line. Identify each point with the integer that multiplies G, and let t be the largest column. Then two sums need 4t < n, and the parabola needs 4t < 3n. Both bounds are checked by [exceptions.py](exceptions.py) for four, five and eight tables.

The forms with a true doubling are different. They double the accumulator R and add the entries of a column to it. Before the last column, 2R plus some of the entries is odd and below n in size, so nothing fails. In the last column, each such form has two exceptional scalars, and the script finds them. The call fails on these scalars, and the test shows this for one of them. The timed forms do not handle these scalars, and this gives them a slight advantage.

[turns.h](../turns.h) times the forms on 256 random scalars, alternating between them. The rows are medians over nine processes of the lower quartile in each process. In the warm calls of the tables the spread of a ratio is mostly below 0.02 and never above 0.05, and in calls from memory it is up to 0.15.

## Limits

- In all forms the interpreter adds a cost to each instruction, and this cost matters more for short runs of elements. Additions in sequence have shorter runs than the wide levels of a tree. In *columns* most of their instructions act on one element and each waits for the instruction before it; in mulx on P-521 they lose more time than their counts indicate.
- In ifma the levels of a tree end in the handler CHORD. Measured against trees without CHORD, Jacobian additions take 10 to 16% longer, XYZZ additions take 5.5 to 10.5% longer, and additions in nine take 1.5 to 7% longer. The last of the Jacobian additions is the code's last level, with CHORD.
- Lookups come first in all forms, so additions in sequence do not overlap them with multiplications.
- In ifma, the comparison of doublings overstates their weight. A bytecode doubling in the slope plane takes 2.0 to 2.4 times as long as a doubling in TWICE, so doublings make up 70 to 73% of the baseline call but 51 to 57% of ECDH in the code. A Jacobian doubling takes 1.40 to 1.48 times as long as one in the slope plane. Applied to the share of doublings in the code, this ratio would lengthen ECDH by an estimated 22 to 27% ([ratios](../../results/ratios.txt)).
- The interpreter puts one element in each lane. The slope plane gains less in a kernel that may assign lanes differently. In [vector](../vector/README.md), with 256-bit IFMA, it needs 0.83 to 0.85 of the time of the best standard or modified Jacobian doubling on P-384 and 0.92 to 0.98 on P-521. On the Intel cores, a kernel with seven multiplications takes 4% less time than the slope plane on P-521.
- In scalar bytecode each sum is an instruction and each multiplication is reduced. This favours the slope plane, which has three differences, over the other doublings, which have six to nine sums; [scalar](../scalar/README.md) compares them as kernels.
- Loops of single elements in the portable C depend on where a build places the interpreter. On Zen 4 a second build moved the ratios on P-384 by up to 0.09 in *bases* and by up to 0.05 in *columns*; in ifma and mulx they moved by less than 0.02.
- The Jacobian formulas are 8M + 3S and 4M + 4S, which have the fewest sums, and not 7M + 4S and 3M + 5S.
- The layouts of *sums* were chosen for trees.
