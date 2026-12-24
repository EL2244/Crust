# Formulas and fields in scalar code

The programs in this directory compare doublings, additions, windows, field arithmetic and whole [k]P on P-384 and P-521 in scalar x86-64 code. They are part of the [ablations](../README.md) of [this note](../../../README.md), which time forms of a computation that differ in one choice. One generator (gen.py in this directory), one register allocator and one schedule search produce all forms, so the forms of a comparison differ only in the choices under test.

With the standard Jacobian doubling and a table made affine by an inversion, [k]P runs between 7 and 13% longer than in the best form for its curve ([ratios](../../results/ratios.txt); Ice Lake, Granite Rapids and Zen 4). With complete formulas, it takes [1.7 to 1.8 times as long as in the best form](../../../writeup/15-worth.md#incomplete-formulas) (comparison *mul*, of whole [k]P, in [summary.csv](../results/summary.csv)). The best form has six-bit windows and doublings in tangent coordinates: the row *six-bit table* on P-384 and the first seven-multiplication form on P-521. Repeat searches of a given form scatter by a few percent ([limits](#limits)).

The programs are written for measurement. Every program is tested against integer arithmetic, and every formula on a curve. Each complete call spans a whole [k]P, from input bytes to affine output bytes, and is tested against `fastp_multiply` in the portable code of the [C implementation](../../../code/small/C.md). None of the programs is proved.

    CORES="2 3 4 5 6 7" sh run.sh my-machine            # about 21 core hours; writes ../results/my-machine/scalar.csv
    ONLY=mul CORES="2 3 4 5 6 7" sh run.sh my-machine   # the whole calls alone, about 6 core hours

The programs need a C compiler, binutils, make and Python 3.9 on x86-64 Linux with BMI2, ADX and AVX2.

| comparison | forms |
|---|---|
| doubling | [tangent coordinates](../../../writeup/02-doubling.md#tangent-coordinates), which add to Jacobian coordinates the numerator L of the tangent slope; textbook (the standard Jacobian doubling); modified Jacobian; both seven-multiplication forms in tangent coordinates, each with 4M + 3S and a multiplication saved in the new N = 2Y or in the new L; 2.5M + 4.5S, which updates Z once for every two doublings; complete; on P-521, with the multiplications as calls and with them inlined (*doubling-in-line*) |
| addition | of an affine point, within a series of consecutive additions: XYZZ, Jacobian, nine multiplications with Y formed only at the end (*run of nine*), complete |
| window | six doublings and an addition, which updates L in 13 or 11 multiplications; complete |
| product, square | P-521: 81 word products, Toeplitz, Karatsuba and [symmetric](../../../writeup/09-field-scalar.md#further-reductions-in-the-number-of-word-products) splits (the last after Granger and Scott), nine full words as limbs |
| carry-product, carry-square | [carry propagation](../../../writeup/09-field-scalar.md#carry-propagation-for-p-521) for P-521, done in series, in three chains of three columns and in parallel |
| reduction-product, reduction-doubling | P-384: [two folds](../../../writeup/09-field-scalar.md#reduction-for-p-384) of high words onto lower ones, reduction from both ends (two words from below, four from above), Montgomery; every multiplication reduced separately |
| mul | whole [k]P: five- or six-bit windows; the table on an isomorphic curve or by an inversion; [paired windows](../../../writeup/04-variable-base.md#paired-windows) (merged digits), which sum the points of neighbouring digits beforehand; textbook; complete; and on P-521 also both seven-multiplication forms (*first* and *second family*) with the addition in 11 multiplications, and 2.5M + 4.5S. The column `ratio` is relative to the six-bit table in tangent coordinates |
| scale | ECDH of the C implementation in the [backend](../../../code/small/MACHINE.md#backends) mulx, run by its [program and by its routines](../../../code/small/MACHINE.md#routines) and timed together with the calls of *mul* |

## Comparability

Inside one comparison the forms agree on the field, its options for the processor core, the call structure (inlined or called) and the search time. One exception: on Zen 4 the windows of P-384 are inlined, but the windows with complete formulas, which are much longer, call their multiplications in the addition. Searches for any form start from the same number of seeds, SEEDS. A row contains the median over those seeds and, under `spread`, their range.

Several forms share code as well. The tangent and textbook windows of P-384 use the same formula lines for the addition. All P-521 forms that implement their multiplications as calls start from a common searched multiplication and squaring. The complete calls share their recoding, table lookups, tests of scalar and point, conversion to affine coordinates and clearing of the stack, and they invert with the bytecode instruction INVERT of the backend mulx. Where a formula can be written in several ways, or a result may stay unreduced, the choice goes by operation count.

## Limits

- Repeat searches of a given form scatter by a few percent. Formulas are ranked only when their gap exceeds that.
- The stored rows of *mul* and of *window* come from separate searches.
- Two complete calls that differ only in the table run the same windows, each with the instruction schedule that the search found. In such a pair both calls see the same variation across seeds (their `spread` values are at most about 0.002 apart), and most of it cancels in the ratio.
- All P-521 kernels here are purely scalar, while the backend mulx and its routine form sums in vector registers.
- The calls of *scale* do other work: they keep the point at a [random scale](../../../writeup/04-variable-base.md#random-scale), return only x and clear 16 KiB of stack or more. Their instruction orders are the same on all cores.

## Files

| file | content |
|---|---|
| run.py | the forms, and the steps from tests to rows |
| kernels.py, kernels521.py, widths.py | the kernels as formula lines, which gen.py translates into word operations |
| gen.py SPEC OUT, formulas.py, dag.py | translation of lines to blocks of word operations with carry chains, an interpreter, test vectors. SPEC is KERNEL/FIELD,option=value,../SHAPE, where KERNEL names one of the kernels |
| f384.py, f521.py, f521full.py | multiplications, reductions, linear operations and bounds |
| anneal.c, graft.py | the search for schedule, registers, flags and encodings (descent guided by the operation count, annealing on a model of the core, then timed changes) and its timer, which subtracts short runs from long runs at 41 addresses while a probe reports the SMT sibling thread as idle |
| whole.py, whole.h, plans.py, tape.py, shell.c, calls.c | complete calls built around a searched window, timed by [turns.h](../turns.h); 9,000 scalars and 200 invalid points compared with the portable code; and a control that leaves the exceptional scalar (the recoded scalar on which the last incomplete addition fails) unhandled and must fail |
| test_lines.py, test_formulas.py, test_formulas521.py | single lines on words that produce rare carries; formulas on points |

The FIELD and SHAPE parts of gen.py's SPEC accept the following values:

- FIELD for P-384: fNM is two folds of N and M words (cut=1 places the first fold between the rows of the product); mNs is Montgomery reduction N words at a time, using shifts; t24 is reduction from both ends.
- FIELD for P-521: s81 (schoolbook), t54 and t54i (Toeplitz, with differences kept positive or signed), k54 (Karatsuba), g45i (symmetric) and n36 (nested Toeplitz), named by their word products and each using nine 58-bit limbs; full, using nine full words.
- SHAPE: inl (everything inlined), mix (calls in the addition), call (each multiplication is a call) or capN (enough calls to hold the loop near N decoded operations).
- The option lazy=0 reduces every multiplication.

