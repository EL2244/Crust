# 15. Comparison and open questions

We rank the techniques of [this note](../README.md) on fast constant-time P-384 and P-521 by measured gain, derive [an order of work](#priorities-for-an-implementation) from the ranking and list the [questions this note leaves open](#open-questions). The gains fall into three ranges.

- The largest speedups come from [what the interface permits](#precomputation-and-batching) (for instance [per-key tables](08-verification.md#per-key-tables) computed once for a verification key, or a batch of signatures) and from the choice of [multiplier and vector width](#vector-width-and-call-rate). In our [C implementation](../code/small/C.md) they are as large as a factor of five or six.
- Changing the [formula or algorithm](#incomplete-formulas), the field arithmetic or the [instruction schedules](#schedules-field-arithmetic-and-inversion) is worth tens of percent.
- [Retuning the parameters](#sensitivity-to-parameters) of a given design, the digit width for example, usually shifts the time by a few percent.

The measured gains hold only for the two curves and for the cores where the code was timed (chiefly Ice Lake, Granite Rapids and Zen 4). Close alternatives [swap ranks from one core to another](#dependence-on-the-processor). Because several speedups remove the same cycles, they do not simply multiply. In [Appendix E](E-results.md#by-step) they are applied in sequence, in one chosen order that goes from AWS-LC to the C implementation with IFMA, the 52-bit multiply-add. The [eight recurring techniques](#recurring-techniques) behind the numbers are general; they apply to other curves.

Figure 15.1 plots the three ranges for a single core. It uses [the terms of chapter 1](01-problem.md#implementations) to say where a technique runs. A *backend* is the arithmetic code for [one kind of multiplier](01-problem.md#multipliers-and-backends), and a *routine* is a whole scalar multiplication in assembly, which on some cores runs instead of the bytecode *programs* of the method that our implementations share. A *family* is a set of designs that share an algorithm and differ only in such parameters as the digit width, and a *claim* is an equation $[s]G=R+[h]A$ of the kind used in Schnorr signatures.

<img src="../figures/15-stakes.png" width="540" alt="Range bars on a logarithmic axis from 0.5% to 500%, titled Cost of each design decision. Between families: verification: per-key tables, 300 to 400%; ECDH: backend, calls 0.03 ms apart, 264 to 319%; ECDH: backend, 3 ms apart, 155 to 295%; claims: alone or in a batch of 64, 247 to 363%; [k]P: complete formulas, 75 to 79%; verification: six stored multiples, 57 to 89%; [k]G: masked lookups or shared scans, 12 to 40%; [k]G: one lookup a pass or several, 14 to 31%; [k]G: mixed additions or tree, 16 to 22%; [k]G: alone or among eight, 14 to 25%; ECDH: Jacobian or slope plane, 4 to 29%; verification: two stored multiples, 7 to 10%. Tuning: programs or routine, 15 to 20%; ECDH: settings of another core, 4 to 17%; ECDH: plain or stored orders, 0.3 to 8%. Layouts and sizes: [k]P, vector: single-table windows, 12%; [k]G: layout in use or fastest, up to 4%; [k]P, scalar: paired windows, 3%; [k]P: table by co-Z additions, 2 to 3%; [k]P: 5-bit or 6-bit digits, 1.3 to 2%.">

*Figure 15.1. For each design decision, how much more time the slower choice takes, for complete calls on Ice Lake, with ranges over curves and backends on a logarithmic scale (a saving of 20% appears as 25%). Batches, stored multiples (counted with the key among them) and eight keys at once are further calls. The bars for per-key tables, backends, routines (the three for mulx and the one that this core selects) and the settings of another core (the routines, fences and widths of Sapphire, Emerald or Granite Rapids) show timings of main calls, with or without routines. The remaining bars show timings of experiments.*

## Priorities for an implementation

The measurements suggest the following sequence of work.

1. Choose the vector width by processor and call rate. Wherever the interface allows, batch calls and store tables.
2. Before any low-level work, adopt the algebraic techniques: [signed odd digits with a proof](06-exceptions.md), common denominators, divsteps, and [tangent coordinates](02-doubling.md#tangent-coordinates), which carry the numerator of the tangent slope alongside the point. None of them requires assembly.
3. In vector code, fill the lanes with independent points whenever such points exist. Keep formulas with full [rounds](01-problem.md#cost-of-a-formula), sets of independent multiplications done in parallel, for the chain of doublings. One such formula is the doubling in the [slope plane](02-doubling.md#the-slope-plane), whose coordinates are formed from tangent slopes and differences of $x$-coordinates; it takes two rounds of four multiplications.
4. Expect little from retuning digit widths. Compare alternatives on complete calls, made under the conditions in which the code will run.

Only integer multiplication may process secret data; floating point is [only for public data](01-problem.md#multipliers-and-backends). On x86-64 without IFMA, the remaining options are scalar code and AVX2 on integer limbs. Our [C and Rust](../code/small/README.md) implementations have both in assembly, and the [Go](../go/README.md) implementation has AVX2 in assembly and portable scalar code.

The [integration guide](A-lifting.md) explains how to proceed. [Chapter 14](14-assurance.md) describes which properties of the code are proved and which are tested, and [appendix C](C-dead-ends.md) catalogues the approaches that are inferior or left out.

## Recurring techniques

The following eight techniques recur at several layers of the implementation.

1. Keep a line instead of $y$. The quantity required by the next step, for example the numerator of the tangent slope at the new point, can be read off the last chord or tangent ([doubling](02-doubling.md#the-tangent-identity), [addition](03-addition.md#mixed-addition-with-the-tangent-update)).
2. Use a common denominator. Points with the same nonzero $Z$ are affine points of an isomorphic curve ([trees](03-addition.md#scales-and-isomorphic-curves), [tables](04-variable-base.md#single-table-windowed-method), [batches](08-verification.md#batch-verification)).
3. Minimize rounds in vector code, in which an empty lane is as expensive as a full one ([doubling](02-doubling.md#doubling-in-vector-lanes), [windows](03-addition.md#windows-in-rounds-of-four)).
4. Move work off the critical path. The doublings form a serial chain, but a large part of the other work can overlap with them ([tables and sums](04-variable-base.md#additions-on-and-off-the-chain), [the update in the inversion](07-inversion.md#interleaving-the-update), [carries](09-field-scalar.md#vector-assisted-multiplication-for-p-521)).
5. Absorb constants into the representation, with the ring, the scale or the sign chosen such that the constants take no instructions ([limbs](09-field-scalar.md#mixed-radix-representations-of-p-521), [accumulators](10-field-vector.md#accumulator-initialization-and-biased-limbs), [ECDH from $x$ alone](04-variable-base.md#ecdh-from-the-x-coordinate)).
6. On secret data, exclude exceptional cases by proof and run the fast formula unconditionally ([additions](06-exceptions.md#the-odd-digit-lemma), [step counts](07-inversion.md#step-bounds)).
7. For public data, and for results from an untrusted search, compute a candidate quickly and verify it cheaply ([verification](08-verification.md#fast-path-and-complete-path), [assembly](14-assurance.md#verified-checkers)).
8. Measure whole calls, because clock frequency, warm-up, instruction decoding and caches all enter into the cost ([microarchitecture](11-machine.md), [timing](12-search-measure.md#timing-whole-calls)).

<img src="../figures/00-moves.png" width="540" alt="Eight recurring techniques as rows: keep a line instead of y; use a common denominator; minimize rounds; move work off the critical path; absorb constants in the representation; exclude exceptional cases by proof; compute a candidate, verify it cheaply; measure whole calls. Seven layers as columns: doubling, addition, scalar multiplication, inversion, verification, field, machine. Disc area shows the number of ideas in this note that use each technique in each layer.">

*Figure 15.2. The size of each disc is the count of ideas in this note that apply a given technique at a given layer. Rows are in the same order as the list above.*

[The concept map](../map/README.md) lists each idea in this note together with its links.

## Measured gains

Here *speedup* means the alternative's time divided by the time with the technique; a value of 1.25, for example, means that the alternative requires 25% more time. If no other set of cores is stated, a range covers the three cores Ice Lake, Granite Rapids and Zen 4.

By default, each technique is measured by building two forms that differ only in that technique and timing them alternately on the same core, with no pause between calls ([method and data](../bench/ablations/README.md)). Either one part of the [C implementation](../code/small/C.md) is exchanged, or a single generator writes both forms, which then undergo the same search for an instruction schedule. When the schedules of two forms were searched separately, we treat the forms as equal if their times differ by at most about 5% ([chapter 12](12-search-measure.md#comparing-forms)). Differences below that can be resolved when the forms share their assembly.

### Precomputation and batching

The largest gains come from storing work for a key or sharing it among calls. Key agreement and verification are bound by a chain of roughly 380 or 516 dependent doublings. This chain is not removed by any formula we are aware of, but a caller can often sidestep it. When a key is used many times, it suffices to compute its doublings once and store the results. A batch of Schnorr-type signatures that arrive together can share a single chain. Independent calls that arrive at the same time can share a single inversion, and one vector lane can be assigned to each.

| technique | baseline | runs in | speedup |
|---|---|---|---|
| [stored peer tables](04-variable-base.md#stored-peer-tables), at most [81 KiB](../code/small/c/fastp.h) | ECDH without them | main calls | [3.8 to 5.8](../bench/results/ratios.txt) |
| [per-key tables](08-verification.md#per-key-tables), at most 220 KiB | ECDSA verification without precomputation | main calls | [2.7 to 4.8](../bench/ablations/verification/ranges.txt) |
| [batch verification of 64](08-verification.md#batch-verification) Schnorr-type claims | as many ECDSA verifications | further call | 2.9 to 4.8 |
| six [stored multiples of the key](08-verification.md#a-precomputed-multiple-of-the-key), the key among them | ECDSA verification without precomputation | further call | 0.98 to 2.0 |
| the key and one multiple | the same | further call | 0.64 to 1.11 |
| [eight keys or signatures](05-fixed-base.md#eight-way-batches) that share their inversions | single calls | further call | 0.76 to 1.33 |
| [eight ECDH calls](04-variable-base.md#eight-way-batches), one point per lane, in 512 bits | single calls in ifma | [experiment](../bench/ablations/eight/README.md) | 1.07 to 1.43 |

Stored peer tables are comb tables computed once for an ECDH peer's point and kept private. Every row except the last times warm calls of the assembly that each processor selects, on [thirteen server cores](../bench/results/SUMMARY.md#hosts-and-processes) of Intel, AMD and Arm ([first row](../bench/results/small.csv), [rows two to six](../bench/ablations/verification/ranges.txt)). The last row covers the three cores and Zen 5. The first two rows are measured with a single peer or key, and the first row also covers calls from Rust. The low ends of the ranges come from cores on which the baseline has [routines](../code/small/MACHINE.md#routines), which stored tables and further calls do not use. If the routines are switched off, no row falls below 1, and six multiples give at least 1.5.

The gain from a stored multiple depends on the method in which it is used. In a windowed chain, a single multiple, $2^{192}$ times the key on P-384, halves the number of doublings. An [experiment](../bench/ablations/verification/README.md) on six cores measures a speedup of 1.4 to 1.55 from it, on a chain that runs as bytecode and is slower than the comb of the shared method to begin with. That comb has six bases, and a stored base saves only the doublings that separate it from the base below, of which there are 64 on P-384 and 87 on P-521. So the comb gains only a little from a single multiple, while a full set reduces the chain to the column steps ([chapter 8](08-verification.md)).

[Half-size scalars](08-verification.md#half-size-scalars) shorten the chain without any stored state. They are possible when a signature includes its point $R$, which is the case for a Schnorr-type signature ([Lean](../proofs/NistP/Protocol/HalfSize.lean)). They also give a speedup of 1.4 to 1.55 on a chain, while their gain on the comb is small. With $R$ and the key given in full, the further call that uses them has a speedup of 0.64 to 1.10 over ECDSA verification on the thirteen cores. The [example scheme](../examples/schnorr/README.md) also hashes and takes square roots for $R$ and the key, and it is slower than ECDSA verification that is given the key in full. [Adapted to ECDSA](08-verification.md#half-size-scalars-for-ecdsa), where $R$ needs a square root, the method gives a speedup of 1.2 to 1.4 on a chain, but the further call is slower than ordinary verification on all thirteen cores.

[Giving up constant time](08-verification.md#variable-time-double-scalar-multiplication) removes no doublings on its own. The sum $[k_1]G+[k_2]P$, computed as in verification, has a speedup of 1.02 to 1.08 over [a constant-time sum](04-variable-base.md#double-scalar-multiplication), and sparse digits give a windowed chain a speedup of 1.04 to 1.15.

### Vector width and call rate

The cost of ECDH on Ice Lake varies with the backend by a factor of about four, and the ranking of the backends changes as the pause between calls lengthens. Code in 256 bits is fastest for calls in close succession. But this core powers down its wide units when no wide instruction has run for approximately 0.7 ms, and dense wide vector code reduces the clock frequency for the work that follows the call ([chapter 11](11-machine.md)). We account for this with the *server cost* of a call, defined as the time of the call plus the time lost by the other work.

Back to back, ECDH in ifma128, which has no instruction wider than 128 bits, takes [1.62 to 1.65 times as long](../bench/results/small.csv) as in ifma. Server costs with scalar work between the calls appear in the table as multiples of the lowest of them ([data](../bench/clock/results/ice-lake-8375c/pauses.csv), [advice](A-lifting.md#register-width-and-call-rate)).

| pause | lowest cost | highest cost, P-384 | highest cost, P-521 |
|---|---|---|---|
| 0.03 ms | ifma | portable C, 4.2 | portable C, 3.6 |
| 3 ms | ifma128 | avx2, 3.9 | mulx, 2.5 |

With a pause of 3 ms, ifma costs 2.1 times as much as ifma128 in these runs (1.7 times in [small.csv](../bench/results/small.csv)), and other code with 256-bit instructions costs the most (on P-521, mulx adds and carries in 256-bit registers). The table does not include ifma forced into the 512-bit loops that it has for Zen 5. In that form it is slower even back to back, and with a pause of 3 ms it costs 5.5 times the lowest cost on P-384 and 3.5 times the lowest cost on P-521.

### Incomplete formulas

Of all the formula choices, avoiding complete formulas brings the largest gain. Using complete formulas at every step raises the time of $[k]P$ in scalar code by a factor of 1.7 to 1.8 ([experiment](../bench/ablations/scalar/README.md)). Since the reference uses the fastest incomplete forms, this ratio includes the gain from [tangent coordinates](#variable-base-multiplication).

Provided [signed odd digits](06-exceptions.md#the-odd-digit-lemma) are used and the window widths satisfy a size condition, the incomplete formulas of a windowed chain encounter no exceptional case before the final addition ([Lean](../proofs/NistP/Scalar/WindowOdd.lean)). [A small change](06-exceptions.md#removing-the-exceptional-scalar) eliminates the single non-zero scalar, if there is one, that can fail at that addition ([Lean](../proofs/NistP/Scalar/WindowMul.lean)). A window of six doublings and one addition then needs 59 multiplications, compared with 91 in complete formulas.

### Fixed-base multiplication

The next largest gains are in $[k]G$, which underlies key generation and signing. Since it has almost no doublings and consists of about 50 to 100 table lookups and the additions of their results, an improvement to either affects most of the call. The additions are done in a [tree](03-addition.md#levels-and-trees), where points are added in pairs, level by level, with a common denominator for each level. The few doublings left over can be [computed as two sums](03-addition.md#doubling-as-two-sums) or merged with an addition [through a parabola](03-addition.md#addition-through-a-parabola).

The usual constant-time lookup reads the whole table for each digit and masks out all entries but one. Our replacement is [a single scan](05-fixed-base.md#batched-table-scans) of a transposed table, whose shuffles select entries for many digits at once. The results below are for key generation by the programs of the C implementation, without routines, in the [backends](../code/small/MACHINE.md#backends) mulx (scalar) and ifma; in ifma, the scans use four lanes. Scans and table sizes cover Zen 5 as well.

| technique | baseline | mulx | ifma |
|---|---|---|---|
| [trees](../bench/ablations/programs/README.md) | Jacobian additions | 1.17 to 1.23 | 1.17 to 1.22 |
| | additions in XYZZ coordinates | 1.12 to 1.16 | 1.13 to 1.16 |
| trees with doubling as two sums, on four tables | Jacobian additions and doublings | 1.24 to 1.34 | |
| | additions in XYZZ coordinates | 1.15 to 1.23 | |
| [batched table scan](../bench/ablations/layouts/README.md) | masked lookups in compiled C, at their best table size | 1.11 to 1.22 | 1.23 to 1.35 |
| | one lookup in a pass, by the same handler | 1.16 to 1.25 | 1.17 to 1.25 |

Extra memory helps less. Compared with the best tables of 24 to 33 KiB, the [larger tables](05-fixed-base.md#table-size) in use give a speedup of 1.09 to 1.12 in mulx and of 1.02 to 1.09 in four lanes as long as they stay in cache. While in cache, they displace the caller's other code and data.

### Variable-base multiplication

Roughly two thirds of the running time of $[k]P$ is spent in doublings. Each of this note's two doublings, with the layout built around it, improves a complete call by about a tenth over the best alternative that we timed: tangent coordinates in scalar code, and the slope plane in four lanes on P-384.

Since the doubling in [tangent coordinates](02-doubling.md#tangent-coordinates) involves no curve coefficient, the table of multiples can remain at its common denominator, on an [isomorphic curve](04-variable-base.md#single-table-windowed-method) ([Lean](../proofs/NistP/Formulas/Frame.lean)), and need not be inverted. The routines for $[k]P$ with windows follow this approach. In a scalar [experiment](../bench/ablations/scalar/README.md), the speedup over a call with the standard doubling and an inverted table is 1.07 to 1.13 on P-384 and 1.09 to 1.10 on P-521 ([ratios](../bench/results/ratios-more.txt)). Leaving the table uninverted accounts for 1.02 to 1.03 of that factor, and the rest has a cause that differs by curve.

- On P-384, where reductions are expensive, the tangent doubling performs six reductions instead of seven and yields 1.05 to 1.10 by itself.
- On P-521 multiplications are the expensive operation, and the gain comes from combining the [seven-multiplication form](02-doubling.md#seven-multiplications), which saves one of the standard eight, with the [eleven-multiplication addition](03-addition.md#mixed-addition-with-the-tangent-update).

The routines for $[k]P$ on P-521 [with IFMA](../code/small/gen/rows521.go) and [on AArch64](../code/small/gen/a64times.go) use this pair. The [routine with AVX2](../code/small/gen/slope521.go) uses the related 2.5M + 4.5S form, which has more squarings and updates $Z$ once per pair of doublings. The [routine in general registers on x86-64](../code/small/gen/times521x.go) keeps the state of that form, updates $Z$ in every doubling and does its additions and subtractions in vector registers. In purely scalar kernels, a window or a call using that form differs by at most about 5% from one using the standard doubling ([summary](../bench/ablations/results/summary.csv)).

The number of rounds of independent multiplications determines what vector code costs. The [slope plane](02-doubling.md#the-slope-plane) doubles in two full rounds of four, with coordinates that all scale like a slope (Lean, for [the result](../proofs/NistP/Formulas/Doubling/PlaneDblW4m4s.lean) and [the rounds](../proofs/NistP/Formulas/Schedules.lean)). Since we know of no addition in this representation, it only helps in a long chain of consecutive doublings. The [run-time comb](04-variable-base.md#run-time-comb) creates such a chain: it first doubles to obtain a few points, for example $2^{96}P$, $2^{192}P$ and $2^{288}P$, gives each a part of the scalar, and adds afterwards. The shared method has six such bases, and [the routine with IFMA on P-384](../code/small/gen/split384.go) has four.

The table gives the speedups of the slope plane in this routine for P-384. The two layouts without a comb are [experiments](../bench/ablations/shapes/README.md) built from the parts of the routine. Both double on the chain in tangent coordinates, which is also how the routine doubles between additions. [Merged digits](04-variable-base.md#paired-windows) are a layout in which the points of neighbouring digits (here four of them) are summed in the lanes before entering the chain. This layout is the faster of the two. The other layout has a single table. The routine is selected only on Sapphire Rapids. On Ice Lake and Zen 4 the six bases of the shared method come within 2.5% of it.

| measured on | baseline | three cores | Sapphire Rapids |
|---|---|---|---|
| one doubling | the doubling used between additions | 1.20 to 1.24 (1.15 to 1.17 in [test kernels](../bench/ablations/vector/README.md)) | 1.12 |
| complete call | merged digits | 1.09 to 1.11 | 1.06 |
| complete call | a single table | 1.12 to 1.16 | 1.08 |

How large the advantage is depends on the lane assignment and on the core. With both doublings run as bytecode, ECDH in ifma, which keeps one element in each lane, takes 1.28 to 1.32 times as long with Jacobian doublings as with the plane, and ECDH in mulx takes 1.02 to 1.07 times as long. In both backends, [running as bytecode favours the plane](02-doubling.md#whole-calls-of-the-c-implementation), because ifma cannot choose another lane assignment and mulx reduces every multiplication and runs every sum as a separate instruction.

Programs and routines can also be [compared as whole designs](../bench/ablations/shapes/README.md), which differ in more than the layout. In that comparison the comb is not always the fastest. On P-521 with IFMA, the comb competes with [a routine with paired windows](../code/small/gen/paired521.go), the two-digit special case of merged digits. The comb of the shared method takes 0.96 times as long as that routine on Ice Lake; the ratio is 1.03 on Zen 4, 1.08 on Granite Rapids and 1.18 on Sapphire Rapids. On Zen 5, where the comb runs in 512 bits, it takes 0.72 times as long. In mulx, the routines with a single six-bit table have a speedup of 1.10 to 1.29 over the comb on both curves and these five cores. [Chapter 2](02-doubling.md#comparison-and-measurements) compares the doublings for every multiplier, and [chapter 4](04-variable-base.md#comparison-of-the-layouts) compares the layouts.

### Schedules, field arithmetic and inversion

Instruction schedules, field arithmetic and the final inversion bear on both $[k]G$ and $[k]P$. Scheduling as a whole counts for as much as a good formula: without any scheduling, calls on Neoverse V2 take [1.25 to 1.50 times as long](../bench/ablations/orders/README.md). The last step, in which we [find schedules by timing](12-search-measure.md#searching-for-instruction-schedules) candidates on a core, counts for less. Calls on six x86-64 cores take 1.00 to 1.09 times as long if the instructions are left in the generator's own arrangement rather than put in the [stored orders](../code/small/gen/README.md#orders) found this way.

The field-arithmetic savings depend on the prime. The rows below refer to scalar test kernels.

| technique | baseline | measured on | speedup |
|---|---|---|---|
| P-521: [54 word products](09-field-scalar.md#toeplitz-multiplication-for-p-521) | schoolbook, 81 | one dependent multiplication | 1.21 to 1.28 |
| P-384: [reduction by two folds](09-field-scalar.md#reduction-for-p-384) | Montgomery reduction | one doubling | 1.13 to 1.19 |
| P-384: [one reduction for a sum of products](09-field-scalar.md#lazy-reduction) | one reduction per multiplication | one doubling | 1.13 to 1.18 |

Inversion relies on the [divsteps](07-inversion.md#divsteps) of Bernstein and Yang, a constant-time gcd. The squarings of an inversion by Fermat's little theorem, run as bytecode, alone take 3.9 to 4.8 times as long as our inversion in the portable backend and 4.5 to 9.1 times as long in mulx. The steps work on single words, while [the update of the full-size operands](07-inversion.md#interleaving-the-update) runs concurrently in vector registers. In ifma, this lengthens a batch of divsteps by at most 7% ([measurements](../bench/ablations/divsteps/README.md)).

In the [period-three rule](07-inversion.md#divsteps-with-public-signs), the signs and counter increments depend only on the step number modulo three and are therefore public. It takes 15% more steps than the usual rule, but each step is shorter. Inside the inversion of ifma, the speedup is [1.16 to 1.19](07-inversion.md#measured-gain) on the two Intel cores and 1.03 to 1.05 on Zen 4, with the same search for schedules applied to all forms on each core. These runs use batches of 51 steps, which give the usual rule more steps than it needs. Computed for batches that fit that rule, the speedups are 1.13 to 1.16 on the two Intel cores and 1.01 on Zen 4. With the single instruction order that the shared assembly uses on all cores, the period-three rule brings no speedup on Zen 4.

## Sensitivity to parameters

Parameter choices have little effect, and an implementer can often choose a simpler layout at the cost of only a few percent. Simplifying everything together gives up more. Changing the algorithm is a different thing from changing a parameter.

The digits of $[k]P$ show why parameters matter little. A wider digit needs fewer additions but a larger table. The doublings are the same at every width, and the total has a broad minimum. In scalar code on Ice Lake, Granite Rapids and Zen 4, five-bit digits cost roughly 2% more than six-bit ones. In four lanes without the run-time comb, only 20 to 25% of a P-384 call depends on the digits. For these calls, [a cost model](04-variable-base.md#choice-of-digit-widths) for Ice Lake adds up the measured cycles of the steps as if none of them overlapped. It finds that none of 55 ways of splitting the scalar improves on the merged digits that we timed, and that 13 come within 2% of them. In the timings, a single six-bit table takes 3 to 5% longer than merged digits (its bar in Figure 15.1 has the run-time comb as baseline).

The size of the $[k]G$ tables is the one parameter that matters more. Even for these tables the time falls slowly beyond about 30 KiB in ifma and 60 KiB in scalar code, and once the tables outgrow the cache the gain usually [turns into a loss](05-fixed-base.md#table-size).

Within the models of [appendix D](D-bounds.md), the operation counts of the doubling cannot be lowered either. Each count equals a lower bound that is proved in Lean within its own model. A division-free doubling that reads only the tangent coordinates and works on every curve needs seven multiplications and six reductions. A division-free chain of doublings whose formulas are identities on the curve needs two rounds per bit on average, which the slope plane attains between the conversions at the ends of a chain.

Switching off the routines of the C and Rust implementations shows how much is lost by simplifying everything. All scalar multiplications then pass through [the shared method](../code/small/c/comb.c), as [bytecode programs](../code/small/MACHINE.md#bytecode-programs) that are decoded in a loop. Only three parts of the group law have dedicated handlers in the assembly: the chain of doublings, the chain of [column steps](04-variable-base.md#one-sign-per-base) and, for IFMA, the end of a level of additions. A routine is written for one operation, curve and multiplier, and has a layout, formulas and lane assignments specific to it. For calls that run a routine, timed back to back and with Apple's efficiency cores left out, the programs take 1.10 to 1.43 times as long for key generation, 1.05 to 1.34 times for signing, 1.04 to 1.31 times for ECDH and 1.04 to 1.67 times for verification ([appendix E](E-results.md#routines-against-programs)). The drawback of the routines is their size: together with their tables, the [sixteen routines](../code/small/gen/README.md#routines) make up about three fifths of the shared assembly.

The insensitivity holds only for the parameters of a fixed algorithm. Replacing one-at-a-time point additions with additions in trees does not count as a parameter change. The same goes for replacing masked lookups with a single scan, and for choosing between paired windows and the run-time comb, a choice whose winner [depends on the core](#variable-base-multiplication). An operation count made for one algorithm does not see such alternatives. Beyond that, a count can predict a gain that timing fails to confirm ([chapter 12](12-search-measure.md#operation-counts-as-predictors)).

## Dependence on the processor

Which of two close alternatives is faster depends on the core, since cores assign instructions to execution ports in different ways ([chapter 11](11-machine.md#other-cores)).

- *Karatsuba at 512 bits.* The method needs fewer multiplications and more additions. Intel's cores send both kinds of instruction to the same two ports, which makes their combined count the only thing that matters. Zen 5 has four vector pipes, two of them for multiplication, and additions can run in parallel with those two ([timing loops](../bench/uarch/README.md#instruction-costs-on-x86-64)). Applied to independent P-521 multiplications, [two levels of Karatsuba](10-field-vector.md#karatsuba-multiplication) beat schoolbook multiplication by a factor of 1.36 on Zen 5 but by just 1.05 on Granite Rapids, which leaves the two about even there ([kernels with the same search](../bench/ablations/vector/README.md)).
- *Karatsuba on Arm.* For P-384 in six words, the benefit of fewer word products is small unless the multiplier is slow. Reducing the word products from 36 to 18 makes a doubling 1.45 times as fast on Neoverse N1 and leaves it unchanged on N3. On V1 the same change makes the doubling take 1.15 times as long, and on V2 it takes 1.10 times as long. With 27 word products, the gain on N1 is a factor of 1.18, and on the other three cores the time changes by no more than 4% up or down ([measurements](../bench/results/tuning/arm.csv), [chapter 9](09-field-scalar.md#64-bit-arm)).
- *Instruction schedules.* When a test kernel uses a schedule found on a different core, it takes 8% longer at the median across Ice Lake, Granite Rapids and Zen 4, and up to 15% longer ([chapter 12](12-search-measure.md#schedules-on-other-cores)).
- *Routines and settings.* None of the five routines with IFMA is selected on all six kinds of core that have the multiplier ([table by core](../code/small/MACHINE.md#routines)). If ECDH on Ice Lake, Granite Rapids or Zen 4 uses the routines and the [fences and widths](../code/small/MACHINE.md#settings-by-core) of another core, it takes [0.94 to 1.18 times as long](../bench/ablations/orders/README.md) among the designs in four lanes, and up to 1.8 times as long with those for Zen 5.
- *Vector width.* On each of Zen 4 and Zen 5, unlike on Ice Lake, a single backend is suitable for ECDH at every call rate that we timed ([table](A-lifting.md#register-width-and-call-rate)). Zen 5 is the only core that runs the chains of doublings and column steps in 512 bits. When it is limited to 256 bits, ECDH on Zen 5 takes [1.27 (P-384) and 1.42 (P-521) times as long](E-results.md#backends-and-options).

## Cost of the default guarantees

By default, the C and Rust implementations clear their secrets and take the same inversion path for every secret input. These guarantees matter most for a short call. For key generation in ifma on Ice Lake, which is done by a routine on P-384 and by a program on P-521, the gains in the table below, measured or estimated, add up to at most an eighth of the time ([shares of the call](../bench/ablations/results/ice-lake/layouts.csv)). The saving for ECDH is smaller, because the inversion is 2 to 4% of the call.

| guarantee given up | gain, P-384 | P-521 | what is lost |
|---|---|---|---|
| the clearing at the end of the call | 8% | 2% | secrets are left in registers and memory after the call |
| the worst-case number of divsteps, estimated from operation counts | 4% | 3% | the same path for every input |

The second row is derived from two figures. The inversion is 20% of the call on P-384 and 15% on P-521 (19% on P-384 and 14% on P-521 when it is [timed separately](07-inversion.md#share-of-a-scalar-multiplication)). With random inputs, the inversion finishes about a fifth early. On P-384 it finishes in 16 of 20 batches of divsteps. On P-521 it finishes after [about 1,062](arguments/divstep-rules/out/facts.txt) of its 1,377 steps, in 21 or 22 of its 27 batches.

There are two ways to use the early finish. A fixed count followed by a test for termination, continuing in the rare cases that are not yet done, gains less: 2% on P-521 with 23 batches. The test branches on a secret, and the chance of the longer path is extrapolated from random inputs. The full gain needs a loop that stops when done. Such a loop can invert $zb$ in variable time, where $z$ is the value to be inverted and $b$ is random. This blinding needs fresh randomness, and the safety of its branches depends on that randomness.

## Open questions

### Formulas

- Does any model combine a doubling in two rounds of four with an addition? The slope plane has such a doubling but no known addition.

- Can two doublings in tangent coordinates be done with thirteen multiplications? Division-free programs [need at least ten](D-bounds.md#limits-of-the-theorems) ([Lean](../proofs/NistP/Formulas/LowerBound/GrowthDoublings.lean)), and fourteen suffice.

- One level of a tree computes $m\ge2$ sums over a common denominator in [$8m-3$ multiplications](03-addition.md#cost-of-a-tree). Is that the least possible for sums of pairs? Three-point additions already shorten a tree of eight points from 50 multiplications to [47](../formulas/catalogue/common/tree-8-47.formula).

- The simplest alternative to the run-time comb is Hamburg's elegant table-free ladder ([2020/437](https://eprint.iacr.org/2020/437)), at [three rounds per bit](04-variable-base.md#alternatives) and with far less code. How close does it get in four lanes?

- Going by the number of operations, the [four-bit window in twelve rounds](03-addition.md#windows-in-rounds-of-four) keeps rounds of four well filled. [As bytecode](../bench/ablations/catalogue/README.md), with every sum a separate instruction, the window is no faster in twelve rounds than in fifteen with IFMA, and no handler or routine has this formula. How much of the advantage survives in vector code written for it?

- What makes the [period-three rule](07-inversion.md#divsteps-with-public-signs) for the inversion work well, and what is the precise count of its steps? The count is [between 999 and 1,014](07-inversion.md#step-bounds) at 384 bits and between 1,357 and 1,377 at 521 bits.

### Protocols

- Is there a way to halve the chain of doublings in a verification for a fresh key and an ordinary signature? For a key used again, a precomputed multiple achieves this. Half-size scalars need the point $R$, but [ECDSA provides](08-verification.md#half-size-scalars-for-ecdsa) only $x(R)$.

- Signing involves two inversions, modulo $p$ and modulo $n$, which the shared assembly runs [concurrently](07-inversion.md#paired-inversions) in ifma. The inversion modulo $n$ depends only on the nonce, so it could overlap with the additions of $[k]G$ instead. How much time, if any, would that save?

### Processors

- The wide units go through a [warm-up period](11-machine.md#power-down-and-warm-up-of-wide-units) after being powered down. Why does that period last seven to nine times as long on our Ice Lake hosts as [Fog](https://www.agner.org/optimize/microarchitecture.pdf) (11.9) reports for a Skylake at 4 GHz? The server part or virtualization may be responsible.

- Client cores that support AVX-IFMA offer the 52-bit multiplier at 256 bits, with sixteen registers. How close to ifma would a backend for them come?

- Can a library safely test whether the wide units are active and choose its vector width on that basis? When the path a call takes depends on the moment the call starts, small differences in the timing of earlier secret-dependent work can be amplified.

- Can a [model of the core](12-search-measure.md#searching-for-instruction-schedules) be made accurate enough to rank instruction schedules near an optimum? Such a model would take the place of the search on each core.

- Processors follow the constant-time model imperfectly ([chapter 13](13-constant-time.md)). Which mechanisms are responsible for the deviations, and what model of the core would account for them, data-dependent prefetchers included?
