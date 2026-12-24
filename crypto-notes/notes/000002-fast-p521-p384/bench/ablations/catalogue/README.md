# The formula catalogue and the layout files as bytecode

These programs run every file of the [formula catalogue](../../../formulas/README.md) and every [layout](../../../proofs/tools-schedule/SCHEDULE.md) of a scalar multiplication in [this note](../../../README.md) on the [bytecode interpreter](../../../code/small/MACHINE.md#bytecode-programs) of the C and Rust implementations, so that each idea recorded there has code that is tested and timed. All 659 formulas and all 65 layouts give the results of plain arithmetic on every [backend](../../../code/small/MACHINE.md#backends), and they fail in the exceptional cases tried, apart from those that a formula file lists under [`excluding` or `needless`](../../../formulas/FORMAT.md#statements), where the result can be right. Among the [ablations](../README.md), a formula is a test kernel and a layout is an experiment. The programs are tested, not proved.

    sh run.sh test          # cc and Python 3; about three minutes on eight cores
    sh run.sh my-machine    # then the timings, into ../results/my-machine/; ten minutes more
    sh run.sh build && python3 formulas.py time tree-8 && python3 layouts.py test p384_adx_base

| file | work |
|---|---|
| [bytecode.py](bytecode.py) | turns a graph of field operations into a program: order, elements, instructions |
| [formulas.py](formulas.py) | a formula file as a program, with tests, changed lines and timings |
| [layouts.py](layouts.py) | a layout as a whole [k]G or [k]P; the same |
| [rows.py](rows.py), [run.sh](run.sh) | the result files; the whole run |
| [machine.c](machine.c) | calls and times the interpreter of [code/small](../../../code/small/), which is built unchanged |

## Formulas

[The catalogue's parser](../../../formulas/tools/formula.py) reads [the file](../../../formulas/FORMAT.md), and the lines of the file become [instructions](../../../code/small/c/machine.h) on field elements. Products whose factors are ready are placed together in one instruction, up to a *width* of 1, 2, 4, 8 or the number of lanes that the file states, and within the rounds that the file marks, if it marks any. One more width, 64, places every product as early as possible, which suits [levels and trees](../../../writeup/03-addition.md#levels-and-trees) of additions. An inversion becomes the instruction INVERT (in variable time for the formulas of [the family on public data](../../../formulas/catalogue/public/README.md)), a square root becomes a chain of squarings, and a test for zero becomes the sign of a table lookup, as in [windows.c](../../../code/small/c/windows.c).

The test passes the results of the interpreter to [the checker of the catalogue](../../../formulas/tools/check.py), which builds inputs from the coordinate systems of a file and judges results by the group law. The points are on P-384 and P-521 when the file allows a = −3, and on random curves over their fields. They include inputs in up to eight of the exceptional cases of the file, as well as equal points, opposite points and the point at infinity. Every backend runs at every width that fits in its memory, and each result must also equal the value of the file's lines evaluated on integers. Three formulas need the square root of a constant that exists in only one of the fields, and they run in that field.

As a control, lines are changed one by one (a sign is flipped, or 1 is added), and each change must make the test fail on one backend. run.sh does this for eight lines of each formula, and with `LINES_CHANGED=2000` it changes all lines of sums and products, as in the [record](../results/zen-4/catalogue-tests.txt).

The table gives times in nanoseconds at the fastest width, for P-384 / P-521. All formulas and backends appear in [catalogue.csv](../results/zen-4/catalogue.csv), for [Ice Lake](../results/ice-lake/), [Zen 4](../results/zen-4/) and [Neoverse V2](../results/neoverse-v2/). Products and instructions are counted at width 1, and the products can [exceed the file's cost](#limits).

| | products | instructions | ifma, Ice Lake | ifma, Zen 4 | mulx, Ice Lake | mulx, Zen 4 | sve, Neoverse V2 |
|---|---|---|---|---|---|---|---|
| the instruction MUL on one element | 1 | 1 | 28 / 35 | 21 / 28 | 25 / 34 | 25 / 33 | 18 / 20 |
| MUL on four | 4 | 1 | 28 / 35 | 21 / 28 | 93 / 113 | 96 / 113 | 62 / 72 |
| ADD on one | 0 | 1 | 9.3 / 12 | 6.0 / 7.5 | 5.7 / 3.9 | 5.2 / 3.1 | 3.3 / 4.6 |
| 2P: [dbl-jac-3m5s](../../../formulas/catalogue/standard/dbl-jac-3m5s.formula) | 8 | 26 | 356 / 422 | 324 / 369 | 284 / 295 | 279 / 281 | 283 / 334 |
| [dbl-tangent-4m4s](../../../formulas/catalogue/doubling/dbl-tangent-4m4s.formula) | 8 | 15 | 239 / 291 | 219 / 260 | 229 / 270 | 225 / 262 | 228 / 259 |
| [dbl-tangent-uvf-4m3s](../../../formulas/catalogue/doubling/dbl-tangent-uvf-4m3s.formula) | 7 | 18 | 269 / 325 | 252 / 293 | 229 / 260 | 225 / 252 | 208 / 245 |
| [plane-dbl-w-4m4s](../../../formulas/catalogue/doubling/plane-dbl-w-4m4s.formula) | 8 | 11 | 154 / 185 | 144 / 174 | 203 / 255 | 201 / 250 | 190 / 218 |
| R + T: [madd-jac-8m3s](../../../formulas/catalogue/standard/madd-jac-8m3s.formula) | 11 | 18 | 286 / 348 | 266 / 315 | 307 / 381 | 311 / 368 | 292 / 334 |
| [madd-xyzz-8m2s](../../../formulas/catalogue/standard/madd-xyzz-8m2s.formula) | 10 | 17 | 248 / 295 | 233 / 269 | 282 / 328 | 286 / 316 | 230 / 267 |
| [chain-add-7m2s](../../../formulas/catalogue/addition/chain-add-7m2s.formula) | 9 | 16 | 243 / 291 | 228 / 269 | 255 / 297 | 259 / 287 | 228 / 266 |
| complete: [add-complete-rcb-12m](../../../formulas/catalogue/standard/add-complete-rcb-12m.formula) | 14 | 43 | 451 / 558 | 413 / 484 | 499 / 528 | 498 / 504 | 360 / 437 |
| [xyzz-complete-13m2s](../../../formulas/catalogue/addition/xyzz-complete-13m2s.formula) | 28 | 90 | 1,126 / 1,346 | 1,046 / 1,221 | 1,151 / 1,464 | 1,135 / 1,361 | 1,073 / 1,231 |
| eight points: [tree-8](../../../formulas/catalogue/common/tree-8.formula) | 50 | 115 | 1,136 / 1,441 | 956 / 1,168 | 1,519 / 1,708 | 1,532 / 1,626 | 1,204 / 1,438 |
| [tree-8-47](../../../formulas/catalogue/common/tree-8-47.formula) | 47 | 140 | 1,546 / 1,960 | 1,399 / 1,692 | 1,649 / 1,800 | 1,679 / 1,714 | 1,284 / 1,546 |
| 2R + four points: [column-4-prepared-31m8s](../../../formulas/catalogue/common/column-4-prepared-31m8s.formula) | 39 | 83 | 969 / 1,242 | 886 / 1,074 | 1,206 / 1,378 | 1,203 / 1,337 | 995 / 1,185 |
| [column-4-doubling-tree-41](../../../formulas/catalogue/common/column-4-doubling-tree-41.formula) | 41 | 97 | 1,109 / 1,413 | 993 / 1,225 | 1,307 / 1,464 | 1,299 / 1,398 | 1,012 / 1,203 |
| [chain-column-4-36m10s](../../../formulas/catalogue/addition/chain-column-4-36m10s.formula) | 46 | 85 | 1,247 / 1,503 | 1,183 / 1,385 | 1,348 / 1,636 | 1,344 / 1,576 | 1,246 / 1,467 |
| 16R + T: [win16-add-12r4](../../../formulas/catalogue/lanes/win16-add-12r4.formula) | 47 | 126 | 1,508 / 1,833 | 1,454 / 1,678 | 1,545 / 1,702 | 1,544 / 1,629 | 1,408 / 1,682 |
| [win16-add-13r4](../../../formulas/catalogue/lanes/win16-add-13r4.formula) | 44 | 112 | 1,410 / 1,736 | 1,355 / 1,576 | 1,437 / 1,623 | 1,431 / 1,583 | 1,208 / 1,446 |
| [win16-add-15r4](../../../formulas/catalogue/lanes/win16-add-15r4.formula) | 39 | 106 | 1,424 / 1,727 | 1,336 / 1,548 | 1,307 / 1,484 | 1,286 / 1,418 | 1,120 / 1,328 |
| 16 odd multiples: [table-16-rounds-119](../../../formulas/catalogue/common/table-16-rounds-119.formula) | 119 | 247 | 2,694 / 3,388 | 2,488 / 2,975 | 3,574 / 4,050 | 3,581 / 3,889 | 2,828 / 3,362 |
| [table-16-coz](../../../formulas/catalogue/common/table-16-coz.formula) | 168 | 274 | 3,741 / 4,562 | 3,576 / 4,209 | 4,638 / 5,781 | 4,684 / 5,516 | 3,770 / 4,372 |

In the interpreter, each sum and each move of a factor to its lane is an instruction with its own loads and stores. With ifma, a sum takes about a quarter to a third of the time of four products. So the order of the formulas depends on their sums as much as on their products or rounds: in tree-8-47, three fewer products give no gain, and in every timing of the table 16R + T is slower in twelve rounds than in fifteen. Such formulas gain in kernels that keep values in registers; [vector](../vector/README.md) and [scalar](../scalar/README.md) compare those kernels.

## Layouts

A layout names tables, lookups and steps on points. All lookups come first and are done by the instruction SCAN, which reads a whole table; a table of more than 64 entries is read in parts. Additions at the same distance from the tables form a level, one for each set of points that share a denominator. The other [steps](../../../proofs/tools-schedule/SCHEDULE.md#steps) become formulas of the catalogue that exclude the same pairs of points: [dbl-tangent-4m3s](../../../formulas/catalogue/doubling/dbl-tangent-4m3s.formula) for 2A, [column-2-20](../../../formulas/catalogue/common/column-2-20.formula) for (R + A) + (R + B), [two chords](../../../formulas/catalogue/addition/dadd-chords-coz-10m4s.formula) for 2R + T, and [the parabola](../../../formulas/catalogue/addition/dadd-parabola-coz-10m3s.formula) in cases where T = −R is allowed, and also for 4R + T after a doubling. An inversion gives both affine coordinates. For [k]P the program also makes the tables, from doublings that the instruction TWICE performs in the [slope plane](../../../writeup/02-doubling.md#the-slope-plane); the tables of G come from plain arithmetic.

The 39 files in [schedules](../../../proofs/tools-schedule/schedules/) and the 26 layouts of a separate list, [catalogue.py](../../../proofs/tools-schedule/catalogue.py), each run on 37 to 573 scalars: the ends of the range, powers of two, the exceptional scalars that the layout lists and their neighbours, and random scalars that read further entries; in the [record](../results/zen-4/catalogue-tests.txt), all entries are read. A scalar fails exactly if a step meets an excluded pair. Fourteen layouts each list two such scalars, and four [near misses](../../../writeup/06-exceptions.md#the-layout-checker) fail on the scalar named in catalogue.py. As a control, four steps of each layout are changed separately, and the test fails for each change.

The table gives the time for one scalar in microseconds, at whichever of the widths 1, 4, 8, 24 and 64 is fastest; [catalogue-layouts.csv](../results/zen-4/catalogue-layouts.csv) has all rows. Products include those for the tables of P. A file's name says which multiplier its layout suits, and chapters [4](../../../writeup/04-variable-base.md), [5](../../../writeup/05-fixed-base.md) and [6](../../../writeup/06-exceptions.md) explain the layouts.

| | entries | products | ifma, Ice Lake | ifma, Zen 4 | mulx, Ice Lake | mulx, Zen 4 | sve, Neoverse V2 |
|---|---|---|---|---|---|---|---|
| P-384, [k]G: key generation of the C implementation, without routines |  |  | 7.3 | 6.0 | 17.2 | 16.0 | 13.1 |
| eight columns of eight, offset 128: [p384_ifma512_base](../../../proofs/tools-schedule/schedules/p384_ifma512_base.json) | 288 | 575 | 10.4 | 8.9 | 19.7 | 18.7 | 15.3 |
| four columns of sixteen: [p384_ifma512_zen5_large](../../../proofs/tools-schedule/schedules/p384_ifma512_zen5_large.json) | 544 | 530 | 9.2 | 7.5 | 18.4 | 17.3 | 15.0 |
| four tables, two sums: [p384_adx_base](../../../proofs/tools-schedule/schedules/p384_adx_base.json) | 320 | 572 | 15.2 | 13.5 | 22.6 | 21.4 | 17.6 |
| P-384, [k]P: ECDH of the C implementation, without routines |  |  | 34.0 | 29.8 | 92.7 | 94.2 | 73.8 |
| four bases: [p384_ifma256_mul](../../../proofs/tools-schedule/schedules/p384_ifma256_mul.json) | 32 | 4,599 | 65.4 | 58.4 | 118.5 | 118.9 | 96.4 |
| eight bases: [p384_avx512f_mul](../../../proofs/tools-schedule/schedules/p384_avx512f_mul.json) | 64 | 5,194 | 58.6 | 51.5 | 130.1 | 130.4 | 103.1 |
| eight bases in pairs: [p384_avx2_mul](../../../proofs/tools-schedule/schedules/p384_avx2_mul.json) | 32 | 4,645 | 56.9 | 51.4 | 116.1 | 116.6 | 94.0 |
| paired windows: [p384_ifma512_mul](../../../proofs/tools-schedule/schedules/p384_ifma512_mul.json) | 40 | 4,308 | 123.5 | 113.9 | 140.7 | 138.1 | 119.2 |
| P-521, [k]G: key generation of the C implementation, without routines |  |  | 11.9 | 9.7 | 26.6 | 24.8 | 20.6 |
| two columns of 44, in a chain: chain_2x6 | 1,379 | 890 | 34.2 | 30.6 | 38.2 | 35.1 | 35.5 |
| pairs, then a chain: pairs_2x6 | 1,380 | 793 | 25.5 | 22.0 | 32.6 | 30.2 | 28.7 |
| whole trees: tree_2x6 | 1,380 | 712 | 19.1 | 15.6 | 28.4 | 26.4 | 23.0 |

The rows compare layouts under one translation. The calls of the C implementation without [routines](../../../code/small/MACHINE.md#routines) are included for scale. The layouts take between about the time of the calls and four times that time: in the calls, the column steps 2R + T (and, with ifma, the ends of levels) are single instructions, whereas here a chain of doublings and additions in bytecode leaves lanes idle.

## Timing

A formula is repeated in a loop of the interpreter, on random field elements, and the time of a program with one pass is subtracted. Constants, including roots of constants, are made before the loop. A formula of up to 100 lines without roots whose results serve again as its inputs, such as a doubling, runs as a chain of four (column `turns` of catalogue.csv), so that each turn waits for the one before. The turns overlap only where the file marks a [periodic schedule](../../../formulas/FORMAT.md#program).

The whole timing is repeated five times, and each time it is divided between two processes that take their timings concurrently. Each repetition reports the minimum of 24 runs (100 runs for a layout, 200 for a call), at the width chosen by an earlier timing. Each row gives the second lowest of the five results, and `spread` gives its relative distance from the second highest, taken for the backend on which that distance is largest. The spread is at most 0.03 in nine rows of ten and is 0.3 at worst. Another run on a shared host can differ by more. In the files for Arm, the column neon-pairs gives the backend neon on P-521 with more products in general registers (`FASTP_PAIRS`).

## Limits

- The interpreter has no halving, selection or sum of products under one reduction. A sum of two products (D in the cost) is reduced twice, and a division by 2 or 3, a selection and a factor above 128 each take a product. If D is counted as two products and a product by a constant as one product, the column `products` therefore exceeds the file's cost in 97 formulas without roots; in 13 it is lower, because equal products are made only once.
- Passes of the loop read the same inputs, so the end of one can overlap the start of the next.
- The lines `identity` of a file, on inputs that are not points, are left to the catalogue's checker.
- The recoding of a scalar is done in Python by the layout checker and is not timed, but the instruction DIGITS, which spreads the recoded scalar into digits for SCAN, is timed. Exceptional scalars are shown to fail and are not repaired. The programs check no input and clear nothing, whereas the calls of the C implementation do both.
- A layout file does not specify the formulas or the denominators. A layout for eight scalars at once (`_x8`) runs for a single scalar, which bears the scans of its large tables alone.
