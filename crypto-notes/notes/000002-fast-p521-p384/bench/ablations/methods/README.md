# Methods in compiled C

Each program in this directory implements methods of field arithmetic, table lookup or inversion that [this note](../../../README.md) describes and that the calls of its [C, Rust and Go implementations](../../../code/small/README.md) either do not use or use in another form. It tests them against plain arithmetic and times most of them beside the nearest alternative; a form with no row in the results is tested but not timed. The code is tested, not proved. Forms in floating point, and the square roots that can lose a carry, are limited to public values.

The programs are part of the [ablations](../README.md). More methods of this kind are options of the generators in [scalar](../scalar/), [vector](../vector/) and [tuning/arm](../../tuning/arm/).

    sh run.sh                                  # tests only, on x86-64 or AArch64 Linux; gcc and clang
    CORES="2 3 4" sh run.sh my-machine         # also writes ../results/my-machine/methods.csv; up to half an hour
    sh count.sh blocks.c doubles521.c exponent.c > ../results/methods-operations.csv

A program is skipped as a whole on any processor that lacks an instruction set named in its "needs" line. [Results](../results/) are stored for Ice Lake, Granite Rapids, Zen 3 to 5 and Neoverse N1, V1 and V2. For some forms, [count.sh](count.sh) counts the vector operations other than loads and stores, and the spills, in the code that clang produces for x86-64.

| file | methods | comparisons | chapter |
|---|---|---|---|
| [slopes.c](slopes.c) | affine sums around one inversion, with the numerator of the slope in the forward pass, or with y read only in the backward pass and the sum negated | slopes | [3](../../../writeup/03-addition.md#levels-with-an-inversion), [5](../../../writeup/05-fixed-base.md#batched-table-scans) |
| [lookups.c](lookups.c) | lookups through shuffles and permutations of bytes and of 16-bit and 32-bit words; tables stored as XOR differences | lookup | [5](../../../writeup/05-fixed-base.md#batched-table-scans) |
| [digits.c](digits.c) | the digits of a comb formed by a transposition of bits, in seven ways, one of which is the three swaps from Warren's *Hacker's Delight* | digits | [5](../../../writeup/05-fixed-base.md#batched-table-scans) |
| [carries.c](carries.c) | sums of table entries with each carry drawn from two words, and the check on the tables that makes this possible | table carries | [5](../../../writeup/05-fixed-base.md#encoding-of-table-entries) |
| [exponent.c](exponent.c) | table limbs converted to doubles with the sign of the digit in the exponent, in two operations versus three and four | sign in the exponent | [5](../../../writeup/05-fixed-base.md#encoding-of-table-entries) |
| [invert.h](invert.h), [invert-avx2.c](invert-avx2.c) | whole inversions with the update in signed limbs, in words with separate signs, and in AVX2 lanes; pairs of inversions modulo p and n, with the steps in two chains or in lanes | update, pair-words | [7](../../../writeup/07-inversion.md#interleaving-the-update) |
| [invert-ifma.c](invert-ifma.c) | the update in the halves of 512 bits, and with IFMA with the signs of the matrix in masks or with offset entries; two quotients from one run; pairs of inversions | update-width, update-signs, quotients, pair-ifma | [7](../../../writeup/07-inversion.md#interleaving-the-update), [7](../../../writeup/07-inversion.md#division), [7](../../../writeup/07-inversion.md#paired-inversions) |
| [roots.c](roots.c) | square roots on P-521 in ten limbs of 52 bits, with bit 520 removed by a complement; carries in part in general registers; halves of an element in adjacent lanes | roots, two roots, carries | [10](../../../writeup/10-field-vector.md#p-521-in-ten-52-bit-limbs), [10](../../../writeup/10-field-vector.md#p-521-with-limb-windows) |
| [p521_columns.c](p521_columns.c) | the Toeplitz multiplication finished all at once, by block rows and by columns, with and without scheduling hints | columns | [9](../../../writeup/09-field-scalar.md#three-way-splitting) |
| [p521_tower.c](p521_tower.c) | vector-assisted multiplication in 256 bits and in 128 bits; squarings done as six small squarings, as four small products and directly | tower-product, tower-square | [9](../../../writeup/09-field-scalar.md#vector-assisted-multiplication-for-p-521) |
| [p521_open_sums.c](p521_open_sums.c) | a doubling with uncarried factors and sums that wrap modulo 2^64 | (not timed) | [9](../../../writeup/09-field-scalar.md#passing-columns-to-the-vector-unit) |
| [p384_order.c](p384_order.c) | folds between the rows of another product; cross products of a squaring in layers and in diagonals | interleaved, cross-products | [9](../../../writeup/09-field-scalar.md#reduction-for-p-384) |
| [p384_chains.c](p384_chains.c) | carry chains on 64-bit Arm as single asm statements | carry-chains | [9](../../../writeup/09-field-scalar.md#compiled-c-and-rust) |
| [order_folds.c](order_folds.c) | a·b + c and strings of twice the length of a scalar modulo the group orders by folds, beside Montgomery's multiplication | order | [9](../../../writeup/09-field-scalar.md#the-folds-at-word-level) |
| [eleven.c](eleven.c) | IFMA on eleven limbs in ring order, with a product as a loop over equal rows, shifts by bytes and a negated result; changes between ten and eleven limbs by multiply-adds | schoolbook, limbs | [10](../../../writeup/10-field-vector.md#multiplication-with-ifma) |
| [ten.c](ten.c) | IFMA on ten limbs in sign and magnitude; two products in one set of columns | signs | [10](../../../writeup/10-field-vector.md#p-521-in-ten-52-bit-limbs) |
| [doubles521.c](doubles521.c) | P-521 in doubles, with chained columns, limb scales aligned to the next unit, products in 121, 66 and 75 limb products, squarings in 66 and 56 limb products, and a change of limbs by rounding | doubles | [10](../../../writeup/10-field-vector.md#double-precision-floating-point) |
| [blocks.c](blocks.c) | three-way Karatsuba on pairs of limbs in doubles, with 24 limb products instead of 36 | blocks | [10](../../../writeup/10-field-vector.md#scaling-carries-squaring-and-the-limit-of-the-method) |
| [arm384.c](arm384.c) | P-384 in sixteen limbs of 24 bits across the lanes of NEON, compared with P-384 in six words | arm-limbs | [10](../../../writeup/10-field-vector.md#products-in-neon) |

## Tests

The head of each file states the ranges of its limbs. [check.h](check.h) provides integers of 1,536 bits with schoolbook arithmetic, and results are compared with these for limbs at both ends of their ranges, for limbs near those ends and for random limbs. Each file also contains planted faults, marked `SPOIL`, and run.sh requires the test to fail in the build with each of these faults.

## Timing

The forms of a comparison alternate within one process. After each sample a chain of dependent instructions measures the clock rate, and on x86-64 a run of independent instructions shows whether another thread shared the core. A process reports the first decile of the samples during which no other thread shared the core. Each row gives the median over those of the nine processes in which the baseline took at most 3% longer than in the quickest process. `runs` counts these processes, from one to nine, and `spread` is the range of their times over the median. Cycles and nanoseconds refer to what the column `op` names, and, in floating point, to one element. The ratio relates the times to those of the form in the column `base`, which is a form of the same program. The column `backend` ends with the compiler.

## Limits

- The compiler chooses the order of the instructions and the registers, and no schedule is searched. Forms of one comparison can differ in the registers that they spill. When gcc and clang disagree, as they do for the folds modulo n or the pairs of inversions in words on Zen 3 and Zen 4, a ratio describes the compiler as much as the method.
- Operands are in the L1 cache, and each form runs alone, without the code that would surround it in a call.
- Forms of different width alternate, so they share the clock rate that the widest of them leaves.
- The lookups leave their results in [planes](../../../writeup/05-fixed-base.md#batched-table-scans). The transposition back to limbs, which costs more for narrower words, is timed in [tables](../tables/).
- The inversions use [half-delta steps](../../../writeup/07-inversion.md#divsteps) in a single order for all cores. The pairs in 64-bit lanes use the [period-three rule](../../../writeup/07-inversion.md#the-period-three-rule).
