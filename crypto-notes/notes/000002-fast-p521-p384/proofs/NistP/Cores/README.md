# Shared modules

The material between the mathematics of [this note](../../../README.md) and the proofs of its code is in six directories: `Word`, `Cert`, `Cores`, `Entries`, `Models` and `Vartime`. Some of their modules are lemmas and [checkers](../../README.md#method) on which the proofs in [`Routines`](../Routines/README.md), [`Small`](../Small/README.md) and [`GoSmall`](../GoSmall/README.md) are built. The others prove methods correct as computations on field elements or on words, and say nothing about code. No theorem here is about a file of an implementation.

A *word function* is a straight-line function on 64-bit words; the symbolic executor of [note 000015](../../../../000015-processor-model/README.md) returns a piece of assembly in this form. A *model* is a scalar multiplication written as a computation in the field, and a *stage* is a piece of it.

A folder such as `P384Ifma256` is named for the curve and for the [multiplier and width](../../../writeup/01-problem.md#multipliers-and-backends) that its layout suits: `Adx` (mulx), `Avx2`, `Avx512f`, `Ifma128`, `Ifma256`, `Ifma512`, `A64` (general registers of AArch64; `A64h` adds NEON to them), `Neon`, `Sve` and `Portable` (no particular multiplier). The Lean calls a full [k]G or [k]P a *core*, and it calls such a layout a *design*. A design is not a backend of the implementations, although two modules that deal with designs are named `Protocol/VartimeBackends*`. A folder's name indicates where a lemma comes from, not who uses it:

| routine | folders of `Models` | folders of `Cores` |
|---|---|---|
| P-384, mulx | `P384Adx` | `P384Adx` |
| P-521, mulx | `P521Adx` | |
| P-521, AVX2 | `P521Avx2` | `P521Avx2` |
| P-384, IFMA | `P384Ifma256` (stored tables) | `P384Ifma256` (with its models); for [k]G also `P384Ifma256Ends`, `P521Ifma256` |
| P-521, IFMA | `P521Ifma256` | `P521Ifma256` |
| P-384, floating point | `P384Avx2` | `P384Avx2`, `P521Avx512f`, `P521Ifma512` |
| P-384, AArch64 | `P384Adx` for [k]G, `Portable` for [k]P | `A64P384`, `P384Adx`, `Portable` |
| P-521, AArch64 | `P521A64`, `P521Adx` | `P521A64`, `P521AdxBase`, `P384Adx` |
| P-384, SVE2 | `P384Sve`, `P384Ifma128` | `P384Sve`, `P384Neon`, `P521Neon`, `P384A64h`, `A64P384`, `P384Adx` |

## Word

Checkers on [word functions](../Word), each with a soundness theorem: that two functions are equal (`Norm`, `Agree`, `Covers`), that a short function occurs in a long one (`Embed`, `Outline`), that a table lookup picks the right entry for every value of its index bits (`Lanes`, `Rows`, `Subst`), and that stored pairs are the named multiples of a point (`TableCheck`). The proofs of all three implementations use `Norm` and `Covers`, and the proofs of the routines use `Embed`, `Outline`, `Lanes`, `Rows` and `TableCheck` as well; no proof of code uses `Agree` or `Subst`.

## Cert

- [`Shell/P384/Defs`](../Cert/Shell/P384/Defs.lean) and [`Shell/P521/Defs`](../Cert/Shell/P521/Defs.lean) define what it means for words to hold a point and for a function to return a multiple: [k]G in Jacobian or homogeneous coordinates (`CoreBaseJac`, `CoreBaseHom`) and [k]P in Jacobian coordinates (`CoreMulJac`). These definitions, and `CoreMulScaled` in [`Cores/Common/Scaled`](Common/Scaled.lean), occur in [the statements on the routines](../Small/Routine/Stated.lean) and are to be read with them. They are written in terms of `val` and `wv` in `Shell/Basic` and `sub` in `Shell/Facts`. `Field` and the rest of `Shell` consist of tactics and lemmas on words as numbers and, for use in `Vartime` and `Cores/Key`, on sums of points.
- [`Inv`](../Cert/Inv) follows [divsteps](../../../writeup/07-inversion.md#implementation) on words, grouped into inner batches (`group`) and batches (`pass`), for the inversions of the three implementations. Two parts serve no implementation: steps in 32-bit lanes for [two inversions at once](../../../writeup/07-inversion.md#paired-inversions) (`Dual`), and a whole inversion in NEON lanes (`NeonMain`), which assumes that its parts on multi-word values meet their specifications and that the number of steps suffices.
- [`Tables`](../Cert/Tables) checks the points of two comb tables of `Models/P521Avx2`; no routine builds on them.

## Cores

The step from word functions to models. [`Glue`](Glue) is the checker that composes stages into one relation on residues. The folders of the table above prove recodings, table lookups and final reductions on words. [`Common`](Common) contains the specifications as the checkers state them, and shows that a function which writes zeros fails `CoreBaseJac` and `CoreMulJac` ([`Small/Routine/Refuted`](../Small/Routine/Refuted.lean) has `CoreBaseHom` and `CoreMulScaled`). [`Layouts`](Layouts) ties the combs of the `Portable` models to their [layout files](../../tools-schedule/SCHEDULE.md).

The folders `Key*` concern sums over [per-key tables](../../../writeup/08-verification.md#per-key-tables), and no implementation relies on them. Their statement has two parts. First, the result is the sum or has Z = 0. Second, Z ≠ 0 when the inputs are the table entries of a single finite point, picked by a scalar whose absolute value is between n and 2n (`High`). `KeyOffset` proves this for a model, and the folders for P-521 prove it under the assumption that the stages meet their relations. `Key/Script` proves it for any chain of programs that passes a check, but that check is not run.

## Entries

Evidence that [the statements on calls](../Machine/README.md#the-statement-about-a-function) have content. Their premises can be met for programs and function signatures of moderate size ([`Premises`](../Entries/Premises.lean), [`A64/Witness`](../Entries/A64/Witness.lean)). The statement for x86-64, `SysV`, is false for 23 functions with one fault each ([`Refused`](../Entries/Refused.lean)). As for [the stricter statements](../Machine/README.md#the-stricter-statements), `Strict` is false for nine functions and `Ordered` is false for three ([`RefusedStrict`](../Entries/RefusedStrict.lean)). The other modules are commands and comparisons for proofs about calls, and specifications on buffers (`Spec`).

## Models

[`Link`](../Models/Link/README.md) is the checker that follows points through a list of stages, and `Specs` contains its rules, [generated](../../tools-models/README.md) from the theorems on formulas. The theorems take two forms. Some say that a model returns the multiple for 1 ≤ k < n, either outright or assuming tables that hold the named multiples. Others say this for every list of steps that passes a check, assuming that the stages meet their relations. The proofs of the routines run such checks on the steps read from assembly.

For ten theorems of the second form, no list of steps is shown to pass their checks. These theorems are here for the definitions and lemmas that others take from their modules. The ten are `mul_sound` in `P521Avx512f`, `P521Ifma256` and `P521Ifma512`, `base_sound` and `scaled_sound` in `P521Ifma256`, `MulStages.sound`, `MulStages.soundOne` and `Comb.sound` in `P521A64`, and `Comb.rel` and `mul_rel` in `P521Avx2`. In `P521Avx2`, the same holds for `Comb.sound` and `mulAccepts_sound`, which these two theorems depend on. `mulRun_sound` in that folder also assumes its check (`mulOk`). The lists for `mul2_rel` and `half_rel` are shown to pass only by compiled evaluation. A routine with such a layout uses a separate theorem. For AVX2 that theorem is `mulAt_rel` in `P521Avx2`, and otherwise it is a theorem in the routine's folder of `Routines`.

The following methods underlie no routine.

- further layouts of [k]G and [k]P, in `P384Avx512f`, `P384Ifma512` and parts of the folders above;
- [eight multiplications in eight lanes](../../../writeup/05-fixed-base.md#eight-way-batches) on P-384 (`X8*`), lane by lane, given that the inversions, shared or not, are right;
- [variable-time sums](../../../writeup/08-verification.md#variable-time-double-scalar-multiplication) of two and four multiples (`Models/Vartime`, `Models/P521Avx2/Vt*`).

For the variable-time sums, the result is the sum or has Z = 0. For most models it is also proved that, on inputs that pass their tests, Z = 0 occurs only at listed relations between the points or at exceptional additions. The models for P-521 with IFMA at 256 and 512 bits, and the theorems of `P521Avx2/Vt*`, have only the first part. `Protocol/Vartime*` take the sums up to bytes, given a complete path and an inversion (for P-521 with IFMA at 128 and 256 bits and with AVX-512F, they do so only for the sum of four). `Undecided*` and `Rare*` in `Protocol` give [bounds on the rate of the complete path](../../../writeup/08-verification.md#rate-of-the-slow-path) on uniform inputs, except for P-521 with IFMA at 256 and 512 bits. The bounds apply to the models, not to an implementation.

[`Satisfiable`](../Models/Satisfiable.lean) shows that some hypotheses that no theorem concludes can be met, such as that tables of the named multiples exist. The checks on lists of steps are not among these hypotheses.

Compiled code reads stored tables from the files `*.S` here ([the command](../Models/Common/Words.lean) `asm_words`, or the parser of assembly) and lists of steps from the files `*.net` ([the command](../Models/Link/NetFile.lean) `net_file`). The theorems on these tables and lists are about what this code read. The statements on the routines do not name these files.

## Vartime

Two methods for public inputs on words, on which no implementation is built.

- [`Lattice`](../Vartime/Lattice) reduces the lattice for [half-size scalars](../../../writeup/08-verification.md#half-size-scalars) and proves that the result is short unless the scalar has a large quotient in Euclid's algorithm. Given pairs as the reduction returns them, it gives bounds on honest inputs for the portable formulas: how often their models need the complete path for an honest signature.
- [`Recode`](../Vartime/Recode) plans sliding windows and proves that it returns either no steps or steps that pass [the check of the list](../../../writeup/08-verification.md#fast-path-and-complete-path). It also proves that the steps fit in the space set aside for them, for any two numbers of full length and for four numbers within stated lengths.

## Compiled evaluation

Seven modules use `native_decide`, all of them for standalone models: `Models/P521Avx2/VtModel` and `VtRuns`, and in `Models/Vartime` the modules `P384Witnesses`, `P521Witnesses`, `P521Ifma256Net`, `P521Ifma512Net` and `P521Ifma512HalfNet`. They run a model on sample inputs, or show that a check accepts a list of steps. One headline theorem, `Models.Vartime.Witnesses384.decided`, depends on them, and [the audit](../../tools-machine/audit.py) fails if any other headline theorem of these directories depends on them.
