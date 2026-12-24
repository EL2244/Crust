# Arguments and searches

This folder gives in full the proofs on paper cited in the chapters and appendices of [this note](../../README.md) on fast constant-time P-384 and P-521, together with the programs behind the results that they describe as searched, counted or checked. Lean checks these proofs only in the parts named. Unless its page says otherwise, a search proves no bound, and a count applies to the program that was counted. Shorter computations are in [programs](../programs/README.md).

## Proofs on paper

The first five entries are lower bounds and models for doubling. They are mostly not tied to our two curves, and the conditions are stated on their pages. Three other groups of arguments are also independent of P-384 and P-521. These are the arguments about the [last addition](../06-exceptions.md#the-last-addition) of a scalar multiplication, in which the sizes can reach the group order; the arguments about [divsteps](../07-inversion.md#divsteps), the steps of the inversion; and the arguments about the random weights of [batch verification](../08-verification.md#batch-verification).

The tables use the word [round](../01-problem.md#cost-of-a-formula) for a set of independent multiplications that run in parallel, and [slope plane](../02-doubling.md#the-slope-plane) for the projective plane of points $(\sigma:t:e)$ built from tangent slopes and differences of $x$-coordinates. A doubling in that plane takes two rounds of four multiplications. The note's formula files make up the [formula catalogue](../../formulas/README.md), and each file gives its program, cost, exceptional cases and theorem.

| folder | used in | result | in Lean | time |
|---|---|---|---|---|
| [plane-forced](plane-forced/README.md) | [appendix D](../D-bounds.md#plane-models) | in plane models of pairs (curve, ±point) doubling has degree at least four, and four in only two models; seven multiplications at two rounds (a program checks one finite list) | degree at least four on one curve; the slope plane determines curve and ±point; the counts at two rounds in each of the two models | seconds |
| [five-reductions](five-reductions/README.md) | [appendix D](../D-bounds.md#six-reductions) | no periodic program reduces only four values per doubling on a curve without a rational point of order two and not isogenous to $j=0$ | all but two steps: the last, and that our curves are not isogenous to $j=0$ | no program |
| [degree-bound](degree-bound/README.md) | [appendix D](../D-bounds.md#six-reductions) | the bound on steps by the degree of the graph; $r$ doublings have degree above $16^r$ | the bounds $4r+1$ and $4r+2$, by another argument | 30 s |
| [one-scale-ladders](one-scale-ladders/README.md) | [appendix D](../D-bounds.md#two-rounds) | more than two rounds per bit for ladders with one scale | none | no program |
| [other-planes](other-planes/README.md) | [appendix D](../D-bounds.md#other-planes-and-tripling) | complete Hesse doubling in 5 + 3 multiplications, triangles of flexes; degrees and costs of triplings | the 3-division polynomials of our curves have no root; the cited formulas of the formula catalogue | seconds |
| [last-addition](last-addition/README.md) | [chapter 6](../06-exceptions.md#the-last-addition) | three short proofs, exceptional scalars for the curves, exhaustive runs on small orders | finite operands for windows and for [run-time combs](../04-variable-base.md#run-time-comb), which begin by doubling $P$ to a few bases; the positive exceptional value; the earlier windows; failure of the two scalars near $2n$ for five-bit windows on P-384 | 10 s |
| [fixed-base](fixed-base/README.md) | [chapter 5](../05-fixed-base.md) | the double-and-add step printed in chapter 5, carries from two words, upper and lower halves, table encodings; counts for alternatives | only the lemmas and formulas cited | 10 s |
| [divstep-rules](divstep-rules/README.md) | [chapter 7](../07-inversion.md#divsteps-with-public-signs) | the Legendre symbol under the period-three rule (divsteps whose signs and increments depend on the step number modulo three); searches over divstep rules; small facts on integers; instruction listings checked against the rules | the statements on the symbol, all but the last | 30 min |
| [verification-cases](verification-cases/README.md) | [chapter 8](../08-verification.md#worst-case-inputs) | a bound for batch weights hashed from a public seed; slow inputs, a wrong precomputed multiple of the key, the shares of claims and batches that follow the complete path in our [C implementation](../../code/small/C.md#further-calls) | the bound for fresh weights that the proof uses | 2 min |
| [limb-margins](limb-margins/README.md) | chapters [9](../09-field-scalar.md#passing-columns-to-the-vector-unit) and [10](../10-field-vector.md#offset-limbs) | the least multiple of $p$ in a P-521 product recombined from six smaller ones is $5p$; margins of limb products in their binades | the multiple $5p$ | 10 min |

## Counts, checks and searches

The folders follow the order of the chapters. Several give short arguments on paper in their READMEs.

| folder | used in | result | time |
|---|---|---|---|
| [doubling-by-price](doubling-by-price/) | [chapter 2](../02-doubling.md#comparison-and-measurements) | the cheapest form of the doubling under several cost models | 30 s |
| [alternatives-points](alternatives-points/README.md) | chapters [2](../02-doubling.md#variants-of-the-step), [3](../03-addition.md#alternatives), [6](../06-exceptions.md#alternatives), [appendix C](../C-dead-ends.md) | linear operations and rounds of programs in the formula catalogue; trees of sums (points added in pairs, level by level) with $y$ left unformed; two arguments on orders of additions, tried on small cases; lengths of batch weights | 20 s |
| [plane-geometry](plane-geometry/geometry.py) | [chapter 2](../02-doubling.md) | exact checks of the geometry of the slope plane: normal form, loci of small order, fixed point, Galois group of round 2 | seconds |
| [printed-additions](printed-additions/check.py) | [chapter 3](../03-addition.md) | the printed programs, read from the chapter and run on both curves and on all inputs of a small curve; counts for trees and four-lane windows | 10 s |
| [table-plans](table-plans/) | chapters [3](../03-addition.md) and [5](../05-fixed-base.md) | plans for tables of odd multiples, trees and wide columns | 90 min |
| [comb-counts](comb-counts/README.md) | chapters [3](../03-addition.md#alternatives), [4](../04-variable-base.md#alternatives) and [5](../05-fixed-base.md#summing-a-column), [appendix C](../C-dead-ends.md#3-addition) | counts for columns, three-point additions, two sums in eight lanes, shared factors, a third table value, stored states, paired windows and doublings without $Z$ | 6 min |
| [variable-base](variable-base/facts.py) | [chapter 4](../04-variable-base.md) | recoding for either sign, counts added up from the formula catalogue and from two [routines](../../code/small/MACHINE.md#routines), six-bit windows run from only the $x$-coordinate, the ladder in three rounds, discriminants of Frobenius | seconds |
| [shapes](shapes/chain_shapes.py) | [chapter 4](../04-variable-base.md#choice-of-digit-widths) | 55 digit layouts for P-384 with IFMA in four lanes, under the costs of [Ice Lake](shapes/out/chain_shapes.txt) and of [four more cores](shapes/out/cores.txt) | seconds |
| [small-comb](small-comb/) | chapters [3](../03-addition.md#implementation), [4](../04-variable-base.md#one-sign-per-base), [5](../05-fixed-base.md#c-rust-and-go-implementations) and [6](../06-exceptions.md#starting-from-2p) | multiplications in the [bytecode programs](../../code/small/MACHINE.md) of our [C and Rust implementations](../../code/small/README.md), other numbers of bases, table sizes, and the layouts of these implementations and of this note's [Go implementation](../../go/README.md); steps from $2P$ on all scalars of small orders | 30 s |
| [comb-offsets](comb-offsets/offsets.py) | [chapter 6](../06-exceptions.md) | the even offsets from 0 to 256 in an eight-lane P-384 comb, given as input to the untrusted Python version of the [layout checker](../06-exceptions.md#the-layout-checker), which rejects a layout or lists its exceptional scalars | seconds |
| [exceptional-scalars](exceptional-scalars/scalars.py) | [chapter 6](../06-exceptions.md) | exceptional scalars of the final combinations of lanes, from the group orders | seconds |
| [divstep-words](divstep-words/README.md) | [chapter 7](../07-inversion.md#alternatives) | radix 4, steps that compare sizes, the rule without a counter, and a two-state automaton for the signs, with fewer steps than half-delta (Bernstein and Yang's divstep with its counter started at $c=0$) | 30 s |
| [joint-digits](joint-digits/) | [chapter 8](../08-verification.md#column-sums-off-the-critical-path) | densities of nonzero columns for six digit sets, sampled; 7/22 for digits up to 3, exactly | 10 min |
| [verification-counts](verification-counts/README.md) | chapter 8, [worst-case inputs](../08-verification.md#worst-case-inputs) and [alternatives](../08-verification.md#alternatives) | a checked recoder; counts for recodings, placed digits, triplings, five ways to sum a batch, and the paths of verification in the C implementation | 5 min |
| [rare-carries](rare-carries/README.md) | chapters [8](../08-verification.md#fast-path-and-complete-path) and [14](../14-assurance.md) | rates of the carries that squarings for public data skip or branch on; points whose roots lose a carry | seconds; 3 h with `count`, which counts lost carries on a processor |
| [scalar-fields](scalar-fields/README.md) | [chapter 9](../09-field-scalar.md#alternatives) | operation counts of products for P-521, carry counts for P-384, the final correction and unreduced sums | seconds |
| [field-counts](field-counts/) | chapters [9](../09-field-scalar.md#further-reductions-in-the-number-of-word-products) and [10](../10-field-vector.md#karatsuba-multiplication) | the test kernels (loops without calls, used to compare forms) with 54 and with 36 word products, Karatsuba levels with IFMA, P-384 in fourteen limbs, each tested and counted; bit products per operation | seconds |
| [alternatives-fields](alternatives-fields/README.md) | chapters [9](../09-field-scalar.md#alternatives) and [10](../10-field-vector.md#alternatives) | counts for a shifted copy of a P-384 operand, Toom-3, ten limbs in mixed additions, doublings with two elements in 512 bits, and twelve limbs | 20 min |
| [compiled-carries](compiled-carries/) | [chapter 9](../09-field-scalar.md), [appendix A](../A-lifting.md#build-and-memory-requirements) | compiled carry instructions in the portable C of the C implementation, with plain sums substituted for intrinsics and with [chains in `asm` statements](compiled-carries/chains.c), and in its mulx assembly; branches in the crate of the Rust implementation on two 32-bit targets | 1 min |
| [vector-operands](vector-operands/README.md) | [chapter 10](../10-field-vector.md#karatsuba-multiplication) | operand sizes for merges, Toeplitz levels, the P-384 fold, which replaces a value's high part by a shorter congruent multiple, and eighteen limbs; starting constants for P-384; counts for ordinary Karatsuba, one Toeplitz level and squarings | 1 min |
| [vector-lanes](vector-lanes/README.md) | [chapter 10](../10-field-vector.md#double-precision-floating-point) | ties and room of chained columns (limb products accumulated by fused multiply-adds), limb windows and NEON products; counts and estimates for P-384 with one element in a register | 10 s |
| [executed-counts](executed-counts/) | chapters [10](../10-field-vector.md#one-round-across-lanes) and [11](../11-machine.md#instruction-decoding) | bytes and vector operations executed by the IFMA and AVX2 code of the shared assembly, in loops and in whole calls, counted by single-stepping (a processor with AVX-512 IFMA is needed) | 2 min |
| [rounded-transform](rounded-transform/transform.py) | [chapter 10](../10-field-vector.md#alternatives) | the floating-point transform with exact rounding: operation counts and sampled column errors | 30 s |
| [wide-builds](wide-builds/) | chapters [11](../11-machine.md) and [13](../13-constant-time.md) | 512-bit instructions that compilers emit for the C implementation for each target, with and without an attribute that turns AVX-512 off | 3 min |
| [counts-and-timings](counts-and-timings/agree.py) | [chapter 12](../12-search-measure.md#operation-counts-as-predictors) | the port bound, the time set by the busiest execution port, against measured cycles on four cores | seconds |
| [builds](builds/run.sh) | [chapter 13](../13-constant-time.md), [appendix A](../A-lifting.md), [code](../../code/small/C.md#building) | for each compiler: loaded words that reach addresses in [a chain of doublings](builds/park.c) that keeps its addresses in vector registers; gathers and masked loads; bytes left by a call of the C implementation ([left.c](builds/left.c), on x86-64 Linux) | 5 min on 8 cores |
| [linear-terms](linear-terms/linear.py) | [appendix C](../C-dead-ends.md#3-addition) | depth, rounds, rounds of squarings, field additions and small multiples of formulas in the formula catalogue | seconds |
| [divstep-forms](divstep-forms/forms.py) | [appendix C](../C-dead-ends.md#7-inversion) | word forms of the divstep run against their rules, with instruction counts and dependency loops; precision of short 2-adic inverses | seconds |
| [scalar-kernels](scalar-kernels/counts.py) | [appendix C](../C-dead-ends.md#9-field-arithmetic-in-scalar-code) | operations of the scalar test kernels by kind | seconds |
| [keccak-layouts](keccak-layouts/layouts.py) | [appendix C](../C-dead-ends.md), [the example Schnorr scheme](../../examples/schnorr/README.md#hashing) | operations per Keccak round in three register layouts, each checked against SHAKE256 | seconds |
| [walks](walks/) | [appendix D](../D-bounds.md#computer-searches) | eight formulas that random walks do not improve | 8 h |

## Running the programs

Each folder that contains programs stores their output under `out/`. Running `sh run.sh` inside a folder regenerates that output within the time given in the tables (on a single core unless stated otherwise) and stops at the first failure. `sh check.sh [FOLDER..]` ([check.sh](check.sh), via [keep.sh](../keep.sh)) runs the same programs (with those of [programs](../programs/README.md) when no folder is named) and fails if any output differs from the stored copy.

For programs whose output depends on the clock, the processor or the compiler (walks, builds, compiled-carries, executed-counts, wide-builds), the output is displayed next to the stored copy instead. Programs that require a different processor (builds, executed-counts, wide-builds) are skipped, and a message is printed.

The costs in `shapes/prices.csv` are computed from timings by [prices.py](../../bench/ablations/shapes/prices.py). The requirements of the programs are given in [REQUIREMENTS.md](../../REQUIREMENTS.md).

## Random walks

One-hour walks starting from eight known formulas find no shorter formula ([output](walks/out/walks.txt)). The result is evidence subject to the blind spots listed below.

A function is represented by its values at 128 random samples over $\mathbb F_{251}$, each sample on a random curve of its own. A scheme is a list of multiplications whose factors and outputs lie in the span of the inputs and the earlier products. Nothing is counted for additions or small constants, and [weights](../02-doubling.md#weights-and-lower-bounds), the powers of $u$ that values pick up when the scale is multiplied by $u$, may be mixed. A walk has this span as its state. A move adds products that agree with others modulo the span and drops those that become redundant, swaps two products for two others, merges two that share a factor, or replaces two with one found as a form of rank two. Schemes along the way may carry one multiplication too many. In the output, `cand` counts the spans visited and `n` is the best count. The walks for doubling use the state $(L,A,D,g)$ of the [doubling in tangent coordinates](../02-doubling.md#seven-multiplications) $X,N,L$ without $Z$, where $g=N^2$, $v=gX$, $A=L^2$ and $D=A-3v$.

A walk has three blind spots. The outputs are fixed, which puts formulas with another denominator out of its reach. It misses formulas that use $a=-3$ or a stored constant, as the coefficients of the curve are random and are not inputs. Most new factors are drawn from a pool of between 45 and 125 values. The pool consists of the scheme's inputs, factors, products and outputs and of sparse random combinations of these with small coefficients, so other factors are seldom tried.

There are five controls ([output](walks/out/controls.txt)). Two walks begin from seven homogeneous multiplications and reach six at once. Three start from the problems of two doublings, of an addition, and of a doubling with an addition, with every tangent built from two multiplications rather than one. They get to the known counts of 12, 13 and 18 in less than a minute. All five rediscover a single known kind of saving, in which mixing weights merges two multiplications into one, either in $N'=2Y'$ or in the tangent $L'$.

## Doubling under a cost model

The solver in [doubling-by-price](doubling-by-price/) is given the [first seven-multiplication form](../02-doubling.md#seven-multiplications) of the doubling (4M + 3S, with one multiplication saved in $N'$) and its neighbours, a period of two doublings, and the costs of a multiplication, a squaring, a reduction, operand preprocessing and linear terms. Among these forms, its answer is optimal.

## Table plans

Two annealing searches look for short plans, for tables of odd multiples and for sums of many points. The best plans for tables are at most two multiplications above the best in the formula catalogue, and those for sums match its best trees of pairs; neither search gives a bound.

`anneal.cpp` anneals over how each odd multiple is computed and in which level. Its count is an estimate. `execute.py` runs each plan on P-384, checks the table and counts once more ([output](table-plans/out/executed.txt)); the two counts differ by two or less.

| entries | plan | executed | formula catalogue |
|---|---|---|---|
| 8 | 3, 5, 10, then $10\pm1,3,5$ | 64 | [65](../../formulas/catalogue/common/table-8-chain.formula), another plan |
| 16 | 3, 5, 7, 12, 24 (nine seeds of twelve) | 117 | [116](../../formulas/catalogue/common/table-16-steps-116.formula) |
| 16 | 3, 6, 12, then 5, 7, 24 (one seed) | 118 | [119](../../formulas/catalogue/common/table-16-rounds-119.formula), [117](../../formulas/catalogue/common/table-16-rounds-117.formula) |
| 32 | 3, 5, 7, 12, 24, 48 (one seed of four) | 213 | [215](../../formulas/catalogue/common/table-32-chain-215.formula) to [211](../../formulas/catalogue/common/table-32-chain-211.formula), another plan |

Neither program models the one multiplication that the formulas with 116, 117 and 211 save by not computing the cube of the last factor.

`columns.cpp` anneals over graphs of sums together with the choice of the sums that share a denominator. It draws its counts from its model and does not execute the plans. For trees of 4, 6, 8, 12 and 16 points it matches the best trees of pairs in the formula catalogue. For nine points it adds a mixed addition costing eleven to a tree of eight. The plain tree needs 63, because it rescales the ninth point at three levels, which takes six multiplications, and then adds it, which takes seven. The model does not include three-point additions; these give the lower counts in the last row.

| points | 4 | 6 | 8 | 9 | 12 | 16 |
|---|--:|--:|--:|--:|--:|--:|
| search | 20 | 37 | 50 | 61 | [82](../../formulas/catalogue/common/tree-12-split.formula) | 112 |
| three-point additions | | [33](../../formulas/catalogue/common/tree-6-33.formula) | [47](../../formulas/catalogue/common/tree-8-47.formula) | [54](../../formulas/catalogue/common/tree-9-54.formula) | [78](../../formulas/catalogue/common/tree-12-78.formula) | [107](../../formulas/catalogue/common/tree-16-107.formula) |

A further column of a comb is costed at the best count for two columns minus the best count for one. Weighted with a squaring at 0.8, these differences are 37.4, 67.4 and 97.0 for 4, 8 and 12 points. The formulas [for four](../../formulas/catalogue/common/column-4-pair-halved.formula), [eight](../../formulas/catalogue/common/column-8-pair-39m13s9d.formula) and [twelve](../../formulas/catalogue/common/column-12-pair-101.formula) have 37.4, 67.4 and 97.6.

## Divstep rules

[divstep_rules.cpp](../programs/divstep_rules.cpp) carries convex hulls of $(f,g)$ through the steps in floating point and counts steps until $g=0$. Since these counts are upper bounds up to rounding, comparing rules amounts to comparing their bounds. Rules that come close at 32 bits are run again at 128 bits. Two searches run them again at 96 bits instead: the search over signs in which every increment is kept, and the search in which a swap may also negate the new $f$. The sign automata are sifted at 16, 32, 64 and 128 bits. Each pass starts from the automata that survived the previous pass, so only the first pass is exhaustive. Because a state is dropped only once all $|f|$ or all $|g|$ are below 1, a count can be one higher than that of a [certificate](../14-assurance.md#verified-checkers), here a [family of polygons](../07-inversion.md#invariant-polygons) accepted by a checker proved sound in Lean. `exact.cpp` redoes the computation in integer arithmetic for the period-three rule and the best automaton, and obtains identical counts.
