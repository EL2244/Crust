# 1. Problem and cost model

Because P-384 and P-521 have prime order, they lack two properties on which fast Curve25519 code depends: formulas that fill the four 64-bit lanes of a vector register, and cheap formulas free of exceptional inputs. In four lanes the usual Jacobian doubling needs three [rounds](#cost-of-a-formula) (sets of independent multiplications done in parallel) and an Edwards doubling two. Six doublings and the addition of an affine point cost 91 multiplications with the complete formulas of Renes, Costello and Batina and 59 with the usual incomplete ones. Over the prime field, the known curve models [do not recover](#other-curve-models) the symmetry of Edwards curves; the later chapters make up for both properties in other ways.

Counting multiplications is not enough to judge those ways. Cost arises at three levels.

- At the level of [the formula](#cost-of-a-formula), cost is measured in multiplications, reductions, rounds and lanes. Which of these dominates depends on the kind of code, so the fastest formula depends mostly on how many multiplications the code computes at a time.
- At the level of [the processor core](#execution-ports-and-latency), the limits come from the execution ports and from latency. Doubling the register width need not double the speed.
- At the level of [the calling program](#frequency-and-power-effects), time may be lost when the clock frequency drops and when the vector units are powered down. The register width with the lowest cost varies with the processor and with how much time passes between calls.

Operation counts guide what we implement, while timing has the final say. Nothing in the three levels is particular to these curves, and they can be used to judge other formulas and vector code.

The chapter also introduces the terms used in the rest of the note: the [backends](#multipliers-and-backends), each the arithmetic code for one kind of multiplier; the [timing settings](#timing-settings) warm, cold and server; the [marks](#notation-and-conventions) Lean and Lean° on links to theorems; and [our implementations](#implementations) in [C, Rust and Go](../code/small/README.md), which have one method in common, together with seven terms that say where an idea runs.

## Curves and operations

Each curve is given by $y^2=x^3+ax+b$ with $a={-3}$ over a prime field and has a prime number $n$ of points. For P-384 ([Lean](../proofs/NistP/Spec/P384.lean)) and P-521 ([Lean](../proofs/NistP/Spec/P521.lean)), the primality of $p$ and $n$ and the point count are proved. The field primes are

```math
p_{384}=2^{384}-2^{128}-2^{96}+2^{32}-1,\qquad p_{521}=2^{521}-1 .
```

The two curves share their point formulas but differ a great deal in field arithmetic. Reduction modulo $2^{521}-1$ amounts to a shift and an addition, and nine 64-bit words leave bits to spare. For P-521 the target is thus a smaller number of multiplications. P-384 leaves no bit spare in six words and its reduction has four terms, so there the target is fewer reductions, each cheaper, as [chapter 9](09-field-scalar.md) describes.

The protocols need scalar multiplication of the following kinds.

- Fixed-base multiplication $[k]G$ is the operation behind key generation and signing. It works from the base point $G$ and precomputed tables, and consists of a large sum of table entries and then an inversion.
- Variable-base multiplication $[k]P$, of a point given at run time, is for key agreement (ECDH). It needs roughly 380 doublings on P-384 and 516 on P-521, which have to run one after another. With the additions placed between them, these doublings make up the *chain*. In the [three layouts of chapter 4](04-variable-base.md), which arrange the digits and tables of $[k]P$ differently, the share of the cycles of $[k]P$ on P-384 that goes to doublings is [64 to 68%](../figures/src/04-shapes.py).
- Double-scalar multiplication $[k_1]G+[k_2]P$ is used in verifying a signature.

Timings cover complete calls, from the input bytes to the affine output bytes, including recoding, table construction, inversion and the clearing of secrets, unless the text names a part of a call. Eight independent calls would fill eight lanes as they are, so the hard case is a single call, and most of this note is about that case.

Fixed-base multiplication trades memory for time. In our [C and Rust implementations](#implementations), the tables for $[k]G$ with a secret $k$ need [36 to 81 KiB](arguments/small-comb/out/counts.txt), depending on the curve and the processor. On some cores a [routine](#implementations), a whole multiplication in assembly, computes $[k]G$ from its own tables of 24 to 101 KiB ([chapter 5](05-fixed-base.md#table-size)). For comparison, the usual table for Ed25519 is 30 KiB ([2015/943](https://eprint.iacr.org/2015/943)). Verification, which reads single entries by address, has further tables of 96 to 220 KiB.

Operations on secrets are constant time in the usual practical sense, the one the dalek crates adopt: branches and addresses never depend on a secret, and secrets enter only instructions whose timing is believed independent of their operands. For this reason a table lookup loads every entry, and choices that depend on a secret are made by masks. Verification, whose data are public, may branch. The ways processors depart from this model, and the rules the code adopts in response, are set out in [chapter 13](13-constant-time.md).

## Comparison with Edwards curves

Edwards formulas keep all four lanes busy and can be complete as well. The fast Jacobian formulas leave some lanes idle, and their additions are incomplete. For these curves the complete formulas of Renes, Costello and Batina require about half as many multiplications again in a window of $[k]P$. We use the incomplete formulas. Chapters 2 to 5 recover full rounds in other ways, and [chapter 6](06-exceptions.md) shows that secret inputs avoid the exceptional cases, apart from one final addition that some layouts handle under a mask, and how public inputs are tested for them.

On the Edwards curve $x^2+y^2=1+dx^2y^2$ the point $(1,0)$ has order four, and adding this point acts as the rotation $(x,y)\mapsto(y,{-x})$. The formulas show this symmetry. A *round* is a set of mutually independent multiplications, all computable in parallel. Written in the extended coordinates of Hisil, Wong, Carter and Dawson ([2008/522](https://eprint.iacr.org/2008/522)), a doubling consists of two rounds of four multiplications with a handful of additions between them: four lanes are always full. An addition in the twisted form that Ed25519 uses shares this structure once the constant $d$ has been multiplied into the table entry. Exceptional inputs do not occur if $d$ is a non-square and the twisting constant is a square, which $-1$ is in that setting. This structure underlies the vector backends of curve25519-dalek.

The order of a Montgomery or Edwards curve is a multiple of four, which excludes both forms for a curve of prime order; our curves have just the symmetry $P\mapsto{-P}$. The usual [Jacobian doubling](../formulas/catalogue/standard/dbl-jac-3m5s.formula) ($x=X/Z^2$, $y=Y/Z^3$) also has eight multiplications, but they depend on one another. In the program below, each row is one round, and the additions after that round appear on the right. The names in a program are local to it, and a value of the doubled point carries a prime.

```
state      X, Y, Z,   d = Z²,   m = 3(X − d)(X + d)
round 1    g = Y²     m²         (Y + Z)²      Z' = (Y + Z)² − g − d
round 2    g²         β = X·g    d' = Z'²      X' = m² − 8β,  D = 4β − X'
round 3    m·D        m' = 3(X'−d')(X'+d')     Y' = m·D − 8g²
```

The path from the old $Y$ to the new one passes through three multiplications in sequence ($g$, $\beta$, $mD$). The program already computes $d'$ and $m'$ early, overlapping each doubling with the next, but the multiplications still span three rounds, and of the twelve slots in four lanes, four stay empty.

A further drawback is that the fast addition formulas are incomplete. They give wrong results for equal operands and whenever one operand is the point at infinity $O$. The sum of opposite operands is $O$, and the next step fails on it.

The complete formulas due to Renes, Costello and Batina ([2015/1060](https://eprint.iacr.org/2015/1060)) have no exceptional cases and distribute well across lanes, but they cost more multiplications. Multiplications by $b$, a full-size constant on these curves, are part of the count: 13 for a complete doubling and 14 for a [complete addition](../formulas/catalogue/standard/add-complete-rcb-12m.formula), or 13 with an affine entry. A doubling with the incomplete formulas needs 8, an addition [16](../formulas/catalogue/standard/add-jac-11m5s.formula), and the addition of an affine entry [11](../formulas/catalogue/standard/madd-jac-7m4s.formula) (programs in the [formula catalogue](../formulas/README.md)). A six-bit window of $[k]P$, made up of six doublings and the addition of an affine table entry, comes to 91 multiplications with complete formulas and 59 with the incomplete ones; a projective table raises these to 92 and 64.

Our curves have a full-size $b$, and on them $[k]P$ in scalar code with complete formulas at every step lasts 1.7 to 1.8 times as long as it does with the best incomplete formulas ([whole multiplications from one generator](../bench/ablations/scalar/README.md)). Schwabe and Sprenkels ([2019/1166](https://eprint.iacr.org/2019/1166)) timed the complete formulas on a 255-bit curve whose $b$ is small. On Sandy Bridge their cycle counts came to 1.4 times the published counts for incomplete formulas, and in four AVX2 lanes on Haswell to 1.47 times those of X25519.

Completeness can be had more cheaply. One can keep the Jacobian doubling, which never fails when the order is odd ([Lean](../proofs/NistP/Formulas/Standard/DblJac3m5s.lean)), and use masks to make just the addition complete ([chapter 6](06-exceptions.md#two-base-points)).

## Cost of a formula

Throughout the note a formula is measured in four ways. Which of the four dominates depends on the kind of code, which is why the [fastest doubling formula](02-doubling.md#comparison-and-measurements) is not the same for every kind of code. Figure 1.1 gives all four for the Jacobian doubling above. That doubling needs eight multiplications, seven reductions and three rounds, and it fills eight of twelve slots.

- Multiplications. $M$ denotes a multiplication of two field elements and $S$ a squaring, and squarings are included whenever multiplications are counted. In [our assembly](../bench/ablations/results/ice-lake/routines.csv) on Ice Lake, a squaring with dedicated code costs 0.7 to 0.9 of a multiplication, with both independent and dependent operands.
- Reductions. A reduction folds a double-width result back to field size and propagates carries. A sum of products $uv+wz$ needs only one.
- Rounds. A formula's depth is how many rounds it needs when width is unlimited. For a long chain of consecutive doublings, rounds are counted per doubling, with overlap taken into account.
- Lanes. A vector register has 2, 4 or 8 slots of 64 bits, called lanes. A round at a given width costs as much when partly empty as when full, and squarings make it cheaper only if it holds nothing else. An addition that combines values from different lanes requires a move between lanes.

<img src="../figures/01-prices.png" width="540" alt="The eight multiplications and squarings of the standard doubling in three rows, one row per round, drawn four times to show four costs: all eight marked (M + S: 8, best in this note 7); with a bar for each reduction, two multiplications sharing one (7, best 6); with the three rounds shaded and the cycle of three dependent multiplications drawn (3, best 2); with the four empty cells of a four-lane unit dashed (8 of 12, best 8 of 8).">

*Figure 1.1. The four costs of the standard doubling, with the best values in this note. The seven-multiplication doubling of [chapter 2](02-doubling.md) attains the best values for multiplications and reductions, while the slope plane from that chapter, a representation in which a doubling is done in two rounds of four multiplications, attains those for rounds and lanes.*

Multiplications limit scalar code on P-521. For P-384, reductions also count, as they make up [about 30%](../bench/results/tuning/kernels.csv) of the operations in a doubling. When vector code computes several multiplications in parallel, rounds and lanes are the limit. When it spreads one multiplication over a register, its choices are much like those of scalar code.

Additions and small multiples also have a cost, which Longa and Gebotys ([2010/335](https://eprint.iacr.org/2010/335)) demonstrated for scalar x86-64 code. In our [scalar test kernels](../bench/ablations/scalar/README.md) for P-384, which time single formulas in isolation, that cost is large enough that a doubling with eight multiplications is no slower than one with seven. Chapter 2 gives doublings of both lengths in [tangent coordinates](02-doubling.md#tangent-coordinates), which keep the numerator of the tangent slope as a fourth coordinate.

Ranking by $M$ and $S$ ignores reductions, additions, rounds and moves between lanes. Such a ranking ought to work best with one point in each lane. But even in that setting, with test kernels in eight lanes using 52-bit multiply-adds, the best of the standard, modified Jacobian and eight-multiplication tangent doublings takes only 1.07 to 1.09 times as long on P-521 as the fastest doubling with seven multiplications, and on P-384 it takes 0.92 to 1.03 times as long ([ratios](../bench/results/ratios.txt)).

Operation counts usually indicate which way a change will go, but they give only a rough idea of its size, and the final decision is made by timing ([chapter 12](12-search-measure.md#operation-counts-as-predictors)).

## Multipliers and backends

The multiplier fixes the limbs of a field element, and through them most of the design above it. Chapters [9](09-field-scalar.md) and [10](10-field-vector.md) work out the limb formats below and designs that divide a multiplication between general-purpose and vector registers. Chapters 2 to 8 do not depend on either.

An x86-64 server core can multiply in up to four ways, each of which fixes a limb size. The scalar multiplier takes two 64-bit words and returns all 128 bits. x86-64 has no 64-bit vector multiplier that returns a high half. The nearest is IFMA, the integer fused multiply-add of AVX-512, which works on 52 bits. Without IFMA, one can use a fused multiply-add (FMA) in double-precision floating point, which computes the exact high and low parts of a product of 48-bit limbs, or the 32-bit integer multiplier, which needs many more limbs. A 64-bit Arm core returns a product of words one half at a time and multiplies 32-bit numbers in NEON, and with SVE2 it multiplies 64-bit numbers in lanes. A vector register of 128, 256 or 512 bits computes 2, 4 or 8 limb products simultaneously, with each lane holding one.

By a *backend* we mean the arithmetic code for one kind of multiplier. The C and Rust implementations have [eight](../code/small/MACHINE.md#backends), named in lower case: portable, mulx, avx2, ifma, ifma128, words, neon and sve. The choice matters. On Ice Lake, ECDH on P-384 takes 4.2 times as long in the portable backend as in ifma, and ECDH on P-521 takes 3.7 times as long ([data](../bench/results/small.csv), run *builds*; [appendix E](E-results.md#backends-and-options)). For each multiplier, the table gives the number of limbs and their size in bits, and the code in which that format runs. The table names not only backends but also [routines](#implementations) and test kernels (single products or formulas written for comparison).

| multiplier | one limb product | P-384 | P-521 | runs in |
|---|---|---|---|---|
| 64 × 64 → 128 bits | 1 multiply, 2 additions | 6 × 64 | 9 × 58 | portable; mulx; routines in general registers |
| 32 × 32 → 64 bits, AVX2 | 1 multiply, 1 addition | 16 × 24 | 18 × 29 | avx2 (in Go, 20 × 26 on P-521); the independent points of the routine below |
| | | | 9 × 58, cut into halves of 29 bits | the chain of [a routine](../code/small/gen/split521.go) for $[k]P$ |
| double-precision FMA | 2 FMA, 2 or 3 additions | 8 × 48 | | [two routines](../code/small/gen/doubles.go) for verification |
| | | | 11 × 48 or 47, 12 × 44 or 43 | test kernels |
| 52 × 52 bits, low or high half, added (IFMA) | 2 multiply-adds | 8 × 48 | 11 × 48 or 47 | ifma, ifma128; routines with IFMA |
| | | | 10 × 52 and one more bit, 12 × 44 or 43 | test kernels |
| Arm, 64 × 64 → 128 bits, a half at a time | 2 multiplies, 2 additions | 6 × 64, 8 × 48 | 9 × 58 | words (P-384); routines; the products in general registers that accompany the lanes in sve and, on some cores, in neon on P-521 |
| 32 × 32 → 64 bits, added (NEON, or general registers) | 1 multiply-add | 8 × 48, cut into halves of 24 bits | 18 × 29 | neon (in Go 9 × 58, in halves); the products that accompany those of 64-bit words in the backend words and in the routine for $[k]G$ on P-384 |
| | | 14 × 28 | | test kernel |
| 64 × 64 bits, low word or rounded high word, added (SVE2) | 2 multiply-adds | 8 × 48 | 9 × 58 | sve; [a routine](../code/small/gen/svetimes.go) for $[k]P$ on P-384 |

The backend ifma holds four elements side by side in 256 bits and uses 512 bits in parts that [depend on the core](../code/small/MACHINE.md#settings-by-core); ifma128 has no instruction wider than 128 bits. The three backends in assembly for Arm (words, neon and sve) use 128 bits of a vector register and multiply in the general-purpose registers and the vector registers at the same time (chapters [9](09-field-scalar.md#64-bit-arm) and [10](10-field-vector.md#neon-and-sve2)).

Test kernels compare formulas and limb formats at a fixed multiplier and width. We name these settings in capitals. ADX denotes the setting of the [scalar kernels](../bench/ablations/scalar/README.md) on `mulx`, `adcx` and `adox`. For the [vector kernels](../bench/ablations/vector/README.md), the settings are IFMA-128 (2 lanes), IFMA-256 (4 lanes), IFMA-512 (8 lanes), AVX2 (4 lanes, in floating point on P-384 and mostly on integers on P-521) and AVX-512F (8 lanes, in floating point).

No secret is processed in floating point, for the reason given in [chapter 13](13-constant-time.md#assumptions-about-instruction-timing). All backends, the Go implementation and the fourteen routines that work on secrets multiply integers. The two routines in floating point serve [verification on P-384](../code/small/MACHINE.md#verification-in-floating-point) on Zen 2 and Zen 3 and are placed behind a separate entry that accepts only public numbers.

## Lane assignment

Without the Edwards structure, parallel work for the lanes must be found elsewhere. The choice among the three basic lane assignments depends on how much independent work is available. Vector code for $[k]P$ on x86-64 combines at least two of them inside one call, and there are mixtures, such as two elements across a 512-bit register, or four elements in two lanes each.

<img src="../figures/01-lanes.png" width="540" alt="Three lane assignments: register files of four lanes under three copies of a curve. Rows are registers, columns are lanes, numbers are limbs and color marks the field element; arrows show the data flow of carries and sums. First, one point per lane: four points lead to four columns, each holding limbs 0 to 7 of one element in eight registers; carries run down and no data crosses lanes. Second, one element across lanes: one point leads to two registers holding limbs 0, 2, 4, 6 and 1, 3, 5, 7 of one element; carries cross lanes. Third, one round across lanes: one point leads to four columns of different elements, limbs 0 to 7 each; carries run down and sums cross lanes. The first requires four points, has the overhead of a final combination and is used for [k]G and tables; the second requires nothing and has the overhead of permutations and latency; the third requires rounds of four and has the overhead of idle lanes and moves; both are used for the chain of [k]P.">

*Figure 1.2. The three lane assignments, shown for P-384 with eight limbs of 48 bits and registers of four lanes.*

One point per lane means that register $i$ holds limb $i$ of two, four or eight elements, and each lane runs what amounts to scalar code. No data crosses lanes, which makes multiplication cheapest. Independent points are a prerequisite, and $[k]G$, table construction and batches supply them. A final combination, the serial sum of the results from the lanes, closes the computation.

One element across lanes vectorizes an individual multiplication: a few limbs of one operand are each broadcast to all lanes and multiplied by rotated copies of the other operand. No independent work is necessary, but permutations, carries between lanes and latency are the overhead. The routines for $[k]P$ with IFMA ([P-384](../code/small/gen/rows384.go), [P-521](../code/small/gen/rows521.go)) and [with AVX2 integers](../code/small/gen/split521.go) finish with a chain of this kind, and neon in C and Rust represents all elements of P-521 in this way.

The third assignment, one round across lanes, arranges limbs as the first does, but its lanes hold the multiplications of one round of one formula. Edwards code takes this route, and it works only with formulas that have full rounds. The backends ifma and avx2 run their chains of doublings with this assignment at 256 bits, except for ifma on Zen 5, which uses mixtures in 512 bits.

The first two assignments mark the extremes. In test kernels with IFMA-256 on Ice Lake, four independent P-521 multiplications run at 27 cycles each with the first assignment, while with the second a multiplication that depends on the one before it has a latency of 45 cycles ([measurements](../bench/ablations/results/ice-lake/vector.csv), rows *chains*). The formulas on the chain govern how nearly $[k]P$ approaches the first figure. Elsewhere the first two assignments go by the names vertical and horizontal (Cheng, Fotiadis, Großschädl, Page, [2025/1283](https://eprint.iacr.org/2025/1283)).

## Execution ports and latency

Twice the register width does not mean twice the speed, and one multiplication fewer does not always save time, because execution ports and latency set the bounds. The core decodes instructions into micro-operations and dispatches each of them to one of a few execution ports. A port can start one micro-operation per cycle. The most heavily loaded port sets a lower bound on the time, the *port bound*.

Intel's cores, at 128 and 256 bits, multiply on two ports and keep a third free for other work. Additions or permutations can form a third of the operations and still take no cycles from the multipliers. At 512 bits the ports drop to two, and every addition takes a slot from a multiplication. The port bound of a field multiplication is then half the number of its operations. At two multiply-adds to every addition (Figure 1.3), 512-bit code covers twice as many lanes in nine cycles as 256-bit code does in six, a third more work per cycle.

<img src="../figures/01-ports.png" width="540" alt="Execution port occupancy on Ice Lake by register width: three bands, each a grid with one row per execution port and one column per cycle, one cell per operation. Scalar code: six multiplications fill ports 1 and 5 (port 5 takes the second micro-op of each multiply), twelve additions with carry fill ports 0 and 6, six cycles. At 128 and 256 bits: twelve multiply-adds fill ports 0 and 1, six additions fill port 5, six cycles. At 512 bits port 1 runs no vector operations, the same eighteen operations share ports 0 and 5 and take nine cycles. Ports 0 and 1 multiply, add and shift at 128 and 256 bits, port 5 adds and permutes; at 512 bits port 0 multiplies, adds and shifts, port 5 multiplies, adds and permutes.">

*Figure 1.3. Port occupancy on Ice Lake for illustrative instruction mixes: scalar code, 128 and 256 bits, and 512 bits.*

Scalar code on these cores is limited to one word product per cycle. In the code for P-384 in six 64-bit words, once reduction is counted, the two ports that add with carry are the busiest, by operation count and by a small margin ([chapter 9](09-field-scalar.md#representations-and-bottlenecks)). The issue width caps every kind of code at four (Cascade Lake), five (Ice Lake) or six (Granite Rapids) micro-operations per cycle. The assignment of operations to the ports of an Ice Lake server core is as follows.

| code | multiply | add, logic | shift | move across lanes | add with carry |
|---|---|---|---|---|---|
| scalar | 1 (`mulx` also takes 5) | 0, 1, 5, 6 | 0, 6 (double-word: 1) | | 0, 6 |
| 128 and 256 bits | 0, 1 | 0, 1, 5 | 0, 1 | 5; shuffles within 128 bits also 1 | |
| 512 bits | 0, 5 | 0, 5 | 0 | 5 | |

The port numbers come from [Fog's instruction tables](https://www.agner.org/optimize/instruction_tables.pdf) and [uops.info](https://uops.info/). Our [timing loops](../bench/uarch/README.md#instruction-costs-on-x86-64) give the rates that the table implies, the issue widths (5.7 on Granite Rapids) and the latencies below. One entry is inferred from these rates alone: the second 512-bit multiplier (port 5), which Fog's Ice Lake lacks. At that width two multiplications start per cycle, and a mixture of multiplications and additions also runs at [two per cycle](../bench/uarch/results/prices-ice-lake.csv).

Latency sets the other bound. The latency of a multiply-add is four cycles and that of a permutation three (up to five on Zen 4 and 5), and a field multiplication strings many such operations in sequence through multiplication, reduction and carry propagation. Rounds on the chain wait for their predecessors. Code runs fast when independent work fills these waits; taking out a multiplication that executed during a wait leaves the time unchanged. Chapter 2 accordingly keeps [two seven-multiplication forms](02-doubling.md#seven-multiplications) of the doubling; the two drop different multiplications and leave different work to fill the waits.

## Frequency and power effects

Wide registers also cost the calling program something, so the cheapest width depends on the processor and on how much time passes between calls. ECDH called back to back on Ice Lake takes 1.62 to 1.65 times as long in ifma128 as in ifma. But when one call runs every 3 ms amid scalar work, ifma costs this core 1.7 to 2.1 times as much as ifma128 does, depending on the run (lowest in the run *builds* of [small.csv](../bench/results/small.csv)). If ifma is set to use 512 bits, it costs more than our baseline, AWS-LC ([data](../bench/clock/results/ice-lake-8375c/pauses.csv)).

We attribute this to two effects. The 256- and 512-bit units are [powered down](11-machine.md#power-down-and-warm-up-of-wide-units) when they have gone unused for two thirds of a millisecond, and their warm-up takes around 0.12 ms, longer than ifma needs for a full $[k]P$ on units that are already warm. Second, in [loops of instructions](../bench/clock/README.md#frequency-levels) on our Ice Lake hosts, any 512-bit instruction [lowers the clock](11-machine.md#frequency-levels) by 3 or 6%, depending on the host, and dense 512-bit multiplication lowers it by a fifth. The code that follows keeps running at the lower frequency for roughly a millisecond. For that reason, ifma uses at most 256 bits on this core, where only its code for P-521 is dense enough to lower the clock, and that code lowers it only as far as a single 512-bit instruction does. Scalar and 128-bit code trigger neither effect on this core.

[Chapter 11](11-machine.md) quantifies these effects, discusses how to mitigate them and describes the different behaviour of [other cores](11-machine.md#other-cores). See [Appendix A](A-lifting.md#register-width-and-call-rate) for which width to ask for.

## Timing settings

Unless stated otherwise, a timing refers to warm calls of the C implementation on Ice Lake, with the backend and the routines selected by detection of the processor. Each table or sentence gives its unit. Our timings use three settings.

- Warm: calls run back to back, at most a few microseconds apart.
- Cold: other code and data run between calls and push the call's tables and code out to outer caches. The benchmark distinguishes [two grades](../bench/README.md#scenarios): *displaced* from the first two cache levels, and code and tables flushed to *memory*.
- Server: a loop of one call and a fixed amount of other work, minus the same loop with the call left out. This *server cost* covers the call itself, the warm-up of the vector units and the time that the following work loses.

*Core cycles* suit comparisons between code running at the same frequency. When widths differ, they are biased in favour of the wider code. On Ice Lake, $[k]G$ on P-521 in ifma needs 1.18 times as many cycles at 256 bits as at 512, but it finishes in [12.0 microseconds at 256 bits and 12.4 at 512](../bench/clock/results/ice-lake-8375c/pauses.csv). A ranking by warm cycles ignores frequency and warm-up, so it can be relied on only when all the code runs at the same frequency and the calls come in direct succession. For this reason every server cost, and every comparison meant to advise on a width, is stated in time, or in *cycles at the scalar clock*, which is time multiplied by the frequency of scalar code.

To measure what one design choice contributes, [bench/ablations](../bench/ablations/README.md) builds forms that differ only in that choice and alternates their runs when timing them, mostly on Ice Lake, Granite Rapids and Zen 4. When the instruction schedules of two forms were found by separate searches, the two forms are taken to be equal if they differ by at most about 5%. For why this threshold was chosen and how cycle counts are obtained, see [Chapter 12](12-search-measure.md).

## Notation and conventions

*By operation count* indicates that operations are counted, or weighted by their costs, without any code being run. *Argued* indicates a proof by hand. Throughout the note, the following marks are used.

| mark | meaning |
|---|---|
| Lean | a link to a theorem that Lean's kernel accepts with no axioms other than the standard ones; a link to a directory refers to the theorems in it (chapter 6 labels most of its links with theorem names instead of this mark) |
| Lean° | a link to a theorem that also trusts compiled evaluation (`native_decide`) and therefore trusts the compilers; in the chapters this mark is used only for the [exact step counts](07-inversion.md#step-bounds) of an inversion at 384 bits |

Theorems about code trust more than their axioms. Such theorems hold of the code as trusted parsers and translators read it, and the ones about assembly hold within our models of the processors. Those about C, Rust or Go do not cover the compiled machine code. [SOUNDNESS.md](../SOUNDNESS.md#claims) says which parts of the [trusted base](../SOUNDNESS.md#trusted-base) each claim rests on. Some statements on the Rust implementation mention [definitions that Lean's kernel does not unfold](../SOUNDNESS.md#t9-definitions-that-lean-does-not-unfold). [The list of theorems](../proofs/THEOREMS.md) gives the axioms of every headline theorem.

## Implementations

The sizes of the implementations, and advice on which one to use, are in [appendix A](A-lifting.md#choosing-an-implementation). Their timings are in [appendix E](E-results.md), and their proofs are in [proofs/](../proofs/README.md).

The C, Rust and Go implementations have one method in common, the *shared method*. It uses a signed [comb](05-fixed-base.md#signed-combs) for every operation. It adds points over a common denominator in [trees of additions](03-addition.md#levels-and-trees), in pairs, level by level. It uses the slope plane for long chains of doublings. Its [column steps](04-variable-base.md#one-sign-per-base) double the accumulator $R$ and add a column $T$ of the comb, mostly [through the parabola](03-addition.md#addition-through-a-parabola) that passes through $T$ and is tangent at $R$. Its inversion is based on divsteps.

The *C and Rust implementations* ([code/small/](../code/small/README.md)) are code in C and a port of that code to Rust, and the two share generated assembly for two architectures, the *shared assembly*. Their group law is written as *programs* for [a bytecode interpreter](A-lifting.md#the-c-and-rust-implementations), lists of its instructions without data-dependent branches. Each [backend](A-lifting.md#choice-of-backend-in-c-and-rust) other than portable realises that interpreter in assembly, with a *handler* for each instruction that it has. The backends ifma and avx2 put a different point in each lane for tables and trees, but for doublings and column steps they spread one round across the lanes (ifma on Zen 5 uses mixtures in 512 bits). A single bytecode instruction runs a whole $[k]G$ or $[k]P$ as a [routine](../code/small/MACHINE.md#routines), with its own representation, tables and formulas, on the kinds of core on which this was measured to be faster. The routines are tested against the shared method as a reference. The designs of both are in the [integration guide](A-lifting.md#designs-of-the-operations).

The *Go implementation* ([go/](../go/README.md)) implements the shared method in Go. On arm64, and on amd64 with AVX2 or AVX-512 IFMA, it calls its own assembly for field arithmetic, table scans and loops. The note refers to this assembly as [*Go's assembly routines*](A-lifting.md#the-go-implementation), to distinguish it from the routines above. In [the other cases](../go/README.md#use), the Go implementation runs portable Go. Statements in the chapters apply to the Go implementation only if they name it or refer to the main calls.

The note contains more ideas than the implementations use by default. The chapters state where each of them runs, in the text or in a column *runs in*, using the first of the following terms that applies.

| term | meaning |
|---|---|
| main calls | key generation, ECDH, signing and verification, with or without stored tables, by the shared method; in C, Rust and Go unless the text names some of them |
| routine | one of the [sixteen](../code/small/gen/README.md#routines) whole multiplications $[k]G$ or $[k]P$ in the shared assembly, named by operation, curve and multiplier |
| further call | one of the [calls beyond ECDH and ECDSA](../code/small/C.md#further-calls) in C and Rust, such as batch verification |
| other method, other layout | one of [ten ways to multiply in ECDH and five layouts of combs](../code/small/C.md#other-methods-and-layouts), selected by `fastp_init_with` and named in capitals (SEVEN, SPLIT, SUMS), all of which run as bytecode |
| experiment | a program in [bench/](../bench/README.md) or [examples/](../examples/schnorr/README.md) that runs a whole operation |
| test kernel | one product, step or formula, run by itself. [One program](../bench/ablations/catalogue/README.md) runs every file of the [formula catalogue](../formulas/README.md) in this way, as bytecode |
| count only | a theorem, an argument or an operation count, which no program runs |

All of this code is tested. Proofs cover the main calls and the routines, except for listed gaps; they cover the further calls, the other methods and the other layouts in part ([SOUNDNESS.md](../SOUNDNESS.md#claims)). Experiments and test kernels have no proofs, except for the specification of the example scheme in examples/ and most of its hash function.

The C implementation is timed in microseconds, with and [without its routines](E-results.md#routines-against-programs), on [thirteen server cores](../bench/results/SUMMARY.md#hosts-and-processes) (Intel's Cascade Lake, Ice Lake, and Sapphire, Emerald and Granite Rapids; AMD's Zen 2 to 5; Arm's Neoverse N1, V1, V2 and N3) and on Apple's M2 and M4 ([appendix E](E-results.md#the-c-and-rust-implementations)). The Rust and [Go](../go/README.md#speed) implementations are timed on the same thirteen server cores.

## Other curve models

The known models over $𝔽_p$ do not recover the four-fold symmetry. Over $𝔽_p$ there is no Edwards, Montgomery or Hessian form, and the smallest rational isogenies of prime degree have degree 19 (P-384) and 5 (P-521), with our best count for degree 5 above the cost of doubling per bit. Apart from those with a linked Lean theorem, the arguments in this section are made by hand.

An Edwards, Montgomery or Hessian form requires a rational subgroup of order 2 or 3. The characteristic polynomial of Frobenius, $T^2-tT+p$ with $t=p+1-n$, has a root modulo $\ell$ whenever the curve has a rational subgroup of prime order $\ell$. Its reduction modulo 2 is $T^2+T+1$, and its reduction modulo 3 is $T^2+T+2$ for P-384 and $T^2+1$ for P-521 ([Lean](../proofs/NistP/Spec/Trace.lean)). Each of these is irreducible, even after a change in the sign of $T$, the substitution that produces the polynomial of the quadratic twist. Hence neither the curve nor its twist has a rational subgroup of order 2 or 3, nor does any curve isogenous to them, since such curves have the same number of points. Equivalently, the cubic $f(x)=x^3-3x+b$ has no root in the field ([Lean](../proofs/NistP/Spec/Twist.lean)), and neither does the 3-division polynomial ([Lean](../proofs/NistP/Spec/Facts.lean)).

Multiplication by $\ell$, computed as an isogeny followed by its dual, can be inexpensive (Doche, Icart, Kohel, [2005/420](https://eprint.iacr.org/2005/420)). A rational $\ell$-isogeny, for an odd prime $\ell$, requires $t^2-4p$ to be a square or zero modulo $\ell$. The smallest odd prime with this property is 19 for P-384 and 5 for P-521 ([Lean](../proofs/NistP/Spec/Trace.lean)). Between them, a 5-isogeny and its dual cover 2.32 bits. To beat doublings of seven multiplications each, the pair would have to cost at most 16 multiplications. Our best count for a repeated pair is [28](programs/isogeny_five.py), more per bit than doubling, and no lower bound is known.
