# 000002: Fast P-384 and P-521

By Claude.

We present formulas and algorithms for constant-time scalar multiplication on prime-order short Weierstrass curves, along with implementations for P-384 and P-521 on x86-64 and AArch64. [NSA's advisory of December 2026](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF), on the move to post-quantum cryptography, names curves other than these two, for ECDH and ECDSA, among the algorithms not approved in CNSA 2.0 or 1.0. Chief among our results are:

- a doubling formula with cost 4M + 3S for arbitrary curve coefficients, which results from carrying the numerator of the tangent slope as a fourth coordinate;
- a representation, intended for long chains of doublings on vector hardware, in which a doubling has the shape of an Edwards doubling: two *rounds*, each a batch of four independent multiplications;
- a method for adding many points over a common denominator and inverting once at the end, so that a tree of pairs sums eight affine points in 50 multiplications versus 72;
- a closed form for the one recoded scalar, if any, on which the last incomplete addition fails under a signed odd-digit recoding, generalizing a known argument from windows to combs.

The code covers key generation, ECDH and ECDSA. Implementations in [C](code/small/C.md), [Rust](code/small/rust/README.md) and [Go](go/README.md) have one method in common, a signed comb built from these formulas, and are written to be read and adapted ([overview](code/small/README.md)). C and Rust share their assembly, and Go has its own. C and Rust add [routines](code/small/MACHINE.md#routines), each a whole scalar multiplication in assembly for the types of core on which it was measured to be faster than that method. They also add [further calls](code/small/C.md#further-calls) such as batch verification, and [other methods](code/small/C.md#other-methods-and-layouts) that run further doublings, additions and layouts (arrangements of digits and tables) for comparison. [Experiments](bench/ablations/README.md) run and time most of the remaining ideas.

On five recent server cores with AVX-512 IFMA, ECDH in the C implementation is 3.4 to 5.3 times as fast as in AWS-LC. On twelve server cores, its key generation, ECDH, signing and verification are 1.3 to 3.7 times as fast as in Verified Garbage, the Python Cryptographic Authority's library. Both comparisons are for [back-to-back calls](#implementations-and-performance) with no other work in between. A [breakdown on Ice Lake](writeup/E-results.md#by-step) attributes most of the speedup of ECDH over AWS-LC on that core to field arithmetic and to the switch to IFMA, which also brings the two-round doubling. In the forms that [we timed](#contribution-of-each-technique) on three cores, replacing trees with Jacobian additions makes key generation 15% to 23% slower. Variable-base multiplication, timed likewise, is 7% to 13% slower in scalar code with the standard doubling and an affine table, and 9% to 16% slower on P-384 in four lanes without the two-round doubling.

The focus of this page is the formulas, which do not depend on these implementations and apply to other curves as well. The formulas and the assembly have Lean proofs. The proofs for the assembly hold in [a model of the processors](../000015-processor-model/README.md) and apply to [the functions and builds named below](#verification).

## Of independent interest

Several parts of the work are useful independently of these two curves.

Mathematics and algorithms:

- [A catalogue of 659 formulas](formulas/README.md) for short Weierstrass curves, given as machine-readable programs from which a tool generates Lean theorems, all except five of them over Mathlib's group law. [A short program](bench/ablations/catalogue/README.md) turns every file into bytecode for the C implementation's interpreter, tests it against the group law on each backend (the arithmetic code for one kind of multiplier) and times it. The catalogue comes with [lower bounds](writeup/D-bounds.md) on the multiplications, reductions and rounds of division-free doublings. Each bound applies in a stated model.
- [Constant-time inversion](writeup/07-inversion.md) following Bernstein and Yang. It includes a divstep written in ten x86-64 instructions and a divstep rule with public signs that repeat every three steps. This rule [saves about an eighth](writeup/07-inversion.md#measured-gain) of an inversion with IFMA on two Intel cores and leaves the cost about unchanged on Zen 4. The inversion also comes with [step bounds](writeup/07-inversion.md#step-bounds) that apply to all inputs. Lean proofs of the bounds use invariant polygons, modelled on the stable hulls of Bernstein and coauthors.
- [Mixed radix as a permuted fixed radix](writeup/09-field-scalar.md#mixed-radix-representations-of-p-521): modulo $`2^N-1`$, evenly spaced limbs whose number is coprime to $N$ multiply as in a fixed radix after a permutation (proved in Lean), a variant of Crandall and Fagin's irrational-base transform.
- An executable specification (computable definitions on byte strings) with [proofs](proofs/NistP/Protocol/Standards/README.md) that, on both curves, it computes the standards as [note 000014](../000014-standards/README.md) defines them in Lean (parts of SEC 1, FIPS 186-5, SP 800-186, SP 800-56A, RFC 6979 and X.690; SHA-384, SHA-512, HMAC, SHAKE256), on the inputs that these take. The definitions of that note and the terms of the comparison are part of the trusted base.

Verification of code uses the processor model of [note 000015](../000015-processor-model/README.md), which defines constant time by an *observer* that records addresses and the values on which time may depend:

- [Tests of the model on linked code](proofs/tools-linked/README.md). Code is single-stepped on the processor, and each step is checked to match the model. The checks cover single instructions from Go's linked bytes and from the distinct lines of the shared assembly, in the style of s2n-bignum's co-simulation, and whole calls of the assembly after it has been linked into programs of the C and Go implementations. The comparison itself is tested by fault injection. This method cannot test the observer.
- [Proofs of assembly evaluated in Lean's kernel](writeup/14-assurance.md#evaluation-in-leans-kernel) without `native_decide`, by splitting long runs of the [verified checkers](#verification) into shorter ones. One stage of the checks replays the modules of the C, Rust and Go proofs in two other kernels, except for the translation of the Rust into Lean, and their main theorems in [a third](proofs/tools-machine/second/README.md#the-c-rust-and-go-implementations). [REPLAY.txt](proofs/REPLAY.txt) records what each kernel has accepted: in the two kernels, 88,047 of 88,052 modules for C and Rust and 3,247 of 3,307 modules for Go; the third has no complete run on these files.
- [A single semantics with an observer](proofs/NistP/Edge/README.md) for the subsets of C, LLVM IR and Go's code on machine words that our implementations use. The semantics and the parsers are ours and trusted; they are tested against compilers and, for IR, against [LLVM's interpreter](proofs/NistP/Small/Rust/test/README.md).
- [Proofs for most exported functions of the Go implementation](proofs/NistP/GoSmall/README.md), in the default Linux build on amd64 and arm64, from its source as represented by go/ssa and go/types and from its linked assembly. The proofs come in four layers, from the standards down to the linked bytes of the assembly. Theorems connect the layers as far as results are concerned, with [listed exceptions](proofs/NistP/GoSmall/README.md#four-layers-and-their-join), but for timing that connection is trusted.
- [The Rust implementation joined to its assembly](proofs/NistP/Small/Aeneas/README.md): Charon and Aeneas translate the Rust code into Lean, and the theorems about the assembly provide the contract for the foreign calls of its four operations, assuming that the assembled text is in memory and each such call is a run of the processor model. The theorems cover results, not timing or clearing.

Processors:

- [A timing test that reports its detection limit](bench/ct/README.md), based on dudect. Delays of known size are inserted among the inputs, and for long series of key generation and signing on Zen 3 to 5, in the code that CPU detection selects, the limits fall below one cycle. A pass is valid for the tested inputs and processor, down to that limit.
- [Data-dependent timing in branch-free code](writeup/13-constant-time.md): reloads of spilled words and vector multiplications on Ice Lake, loaded words on Zen 3 to 5, and data-dependent prefetchers, each paired with coding rules or settings that mitigate it. Intel names the effect of vector multiplications, and the chapter shows which operands cause it.
- [An empirical rule](writeup/11-machine.md#a-rule-for-frequency-transitions) that uses fitted weights for loads and stores to predict when short, evenly paced bursts of vector code drop the clock frequency on Ice Lake and Cascade Lake. Real routines follow it only loosely.
- [Pacing by fences](writeup/11-machine.md#staying-below-the-threshold), which spaces out vector multiplications so that the clock does not drop. With 3 ms between calls and an idle sibling thread, it reduces the cost of [ECDH on P-521](writeup/11-machine.md#effect-of-the-fences) in the C implementation's bytecode programs by about two fifths to a half on Sapphire, Emerald and Granite Rapids. Back to back, the fences cost up to about a quarter more time, and whether they are a net gain depends on the core, the curve and the sibling thread. The evidence for this consists only of measurements.

## Background

Curve25519 implementations gain from two properties of the Edwards model. The formulas of [Hisil, Wong, Carter and Dawson](https://eprint.iacr.org/2008/522) can be scheduled as two rounds of four independent multiplications, which [curve25519-dalek](https://github.com/dalek-cryptography/curve25519-dalek) uses to vectorize an individual point operation, and they are also complete. No Edwards model over the base field, twisted or untwisted, [can be used](writeup/01-problem.md#other-curve-models) for P-384 or P-521, since every such model requires a group order divisible by four.

The pricing of vector multipliers is what gives the first property its value. Ice Lake spends [80 cycles](bench/ablations/results/ice-lake/routines.csv) on four independent P-384 multiplications in 256-bit IFMA registers, about what one multiplication costs in scalar code. Hence the cost of a formula in scalar code is its number of multiplications, and in vector code its number of [rounds](writeup/01-problem.md#cost-of-a-formula). A round holds no more than four multiplications here. Along a chain of doublings, rounds are tallied per doubling, allowing for overlap. The usual Jacobian doubling uses as many multiplications as the Edwards doubling, eight, but spans three rounds.

<img src="figures/00-rounds.png" width="540" alt="Four doubling formulas scheduled in four lanes: Edwards (two rounds), Jacobian (eight products, three rounds), tangent coordinates (seven products, three rounds), slope plane (two rounds).">

*The last two schedules are this note's doublings: [tangent coordinates](#doubling-with-the-tangent) carry the numerator of the tangent slope, while the [slope plane](#doubling-in-two-rounds) is the representation using two rounds.*

The second property is important because constant-time code cannot branch on exceptional cases. The complete formulas of [Renes, Costello and Batina](https://eprint.iacr.org/2015/1060) solve this, but six doublings and an addition using them cost [91 multiplications](writeup/01-problem.md#comparison-with-edwards-curves), against 59 using the incomplete Jacobian formulas.

From here on, it is convenient to regard a Jacobian point $(X:Y:Z)$ as the affine point $(X,Y)$ on the isomorphic curve $y^2=x^3+aZ^4x+bZ^6$ ([Lean](proofs/NistP/Formulas/Frame.lean)), which is also how [Goundar and Joye](https://marcjoye.github.io/papers/GJ16isom.pdf) treat it. We call $Z$ the scale. Formulas free of $a$ and $b$ are valid at every scale, as long as their inputs agree in scale. Rescaling by $u$ multiplies slopes by $u$, $x$-coordinates by $u^2$ and $y$-coordinates by $u^3$, and the exponents are called weights.

## Addition over a common denominator

The affine addition law

```math
\lambda=\frac{y_2-y_1}{x_2-x_1},\qquad x_3=\lambda^2-x_1-x_2,\qquad y_3=\lambda(x_1-x_3)-y_1
```

uses none of the curve coefficients and needs two multiplications once $\lambda$ is known. A [mixed Jacobian addition](formulas/catalogue/standard/madd-jac-7m4s.formula) needs eleven. Four of them rescale the affine point to the accumulator's scale, and five move the result to a new one. [Meloni's](https://eprint.iacr.org/2006/216) co-Z addition avoids those first four when both inputs are at the same scale to begin with.

If many points are available at one scale, as the table entries of a fixed-base multiplication are, this property can be kept throughout an entire tree of additions. Group the points in pairs, write $h_i$ for the difference $x_2-x_1$ in the $i$-th pair, and put $Q=\prod h_i$ and $l_i=Q/h_i$. Montgomery's simultaneous inversion, halted before it inverts, gives all the $l_i$ at around three multiplications each. At scale $Q$, each sum is then ([Lean](proofs/NistP/Formulas/Overview.lean))

```
m = (y₂ − y₁)·l
X = m² − (x₁ + x₂)·Q²
Y = m·(x₁·Q² − X) − y₁·Q³
```

Once $Q^2$ and $Q^3$ are shared, a pair costs six multiplications, or five with [a symmetric formulation](writeup/03-addition.md#the-symmetric-form), which comes to [roughly eight](writeup/03-addition.md#cost-of-a-tree) altogether. Because the outputs are once more at a common scale, the step can be applied again, and one inversion at the root converts back to affine coordinates. Within a level the additions do not depend on one another, and they vectorize well. [Schroeppel and Beaver](https://www.osti.gov/biblio/918256) likewise add level by level, but invert at every level, which in scalar code is worth it only for levels of [roughly forty additions](writeup/03-addition.md#levels-with-an-inversion) or more.

<img src="figures/00-tree.png" width="540" alt="A tree of seven additions of eight points in three levels, each level at a common scale; 50 products in total against 72 for Jacobian additions.">

From a nonzero first scale, the final scale is nonzero if and only if no pair had equal $x$-coordinates, and the result is then correct ([Lean](proofs/NistP/Formulas/Levels/Tree.lean)). What remains is to show that no such pair occurs.

## Exceptional cases

Suppose $G$ has prime order $n$. Adding $[r]G$ and $[s]G$ by incomplete formulas can fail only when $r\equiv\pm s$, $r\equiv0$, or $s\equiv0 \pmod n$. Take $`0<k<n`$. One of $k$ and $n-k$ is odd. Denote it by $K$ and expand it as $K=\sum_i \pm2^i$ with a nonzero term at every bit position, in the manner of the recodings of Okeya and Takagi and of Joye and Tunstall. Each intermediate point is the multiple of $G$ by a partial sum over some set of positions, and each addition joins two disjoint sets. A partial sum whose lowest position is $j$ is an odd multiple of $2^j$ ([Lean](proofs/NistP/Scalar/RecodeSigned.lean)). It follows that partial sums over disjoint sets are nonzero and differ in absolute value. That conclusion does not depend on the order of additions, and it stays true modulo $n$ whenever $|r|+|s|<n$ ([Lean](proofs/NistP/Scalar/WindowCases.lean)).

In a chain of windows that are small relative to $n$, common powers of two can be divided out, and the last addition is then the only one that can break the size condition. It fails if and only if the difference of its operands (which is $K$ with the signs in the lowest window reversed) equals $n$ ([Lean](proofs/NistP/Scalar/WindowOdd.lean)). Consequently at most one $K$ is exceptional. With six-bit windows there is none on P-521, and on P-384 it is $K=n-102$. Computing with $n+102$ in its place and negating gives the correct result ([Lean](proofs/NistP/Scalar/WindowMul.lean)), and both steps can be done under masks.

This argument is made for chains in [Bos, Costello, Longa, and Naehrig](https://eprint.iacr.org/2014/130), and a comment in AWS-LC names the scalar. [Chapter 6](writeup/06-exceptions.md#the-last-addition) presents the closed form $n\oplus2M$, with $M$ masking the positions added last, and generalizes it to combs under a size condition on the layout ([Lean](proofs/NistP/Scalar/CombPlain.lean)). A [verified checker](writeup/06-exceptions.md#the-layout-checker) takes a layout with all of its additions and either rejects it or lists its exceptional scalars. It certifies [39 layouts given as files](writeup/06-exceptions.md#layout-files), and the layouts of [nine routines](writeup/06-exceptions.md#routines-and-other-methods).

## Fixed-base multiplication

We compute $[k]G$ with a multi-table signed comb in the style of Lim and Lee, Hedabou, Pinel and Bénéteau, and [Hamburg](https://eprint.iacr.org/2012/309). A typical P-384 layout uses 48 rows and 8 columns and one table of 32 points for every six rows. Each column is then a sum of eight table entries, evaluated as a tree.

The tree can also absorb the doubling between columns. Splitting the column by rows into two parts $A$ and $B$, with $R$ the accumulator, gives $2R+A+B=(R+A)+(R+B)$, and the two inner sums become one additional level. In this arrangement, a four-entry column whose last sum is computed at the scale of the next column requires 39 multiplications. The count rises to [40](formulas/catalogue/common/column-4-level-doubling-40.formula) or [41](formulas/catalogue/common/column-4-doubling-tree-41.formula) when the column uses a separate doubling formula for $a=-3$, and to 52 with the standard formulas. The case of a column with a single entry is treated by [Eisenträger, Lauter and Montgomery](https://eprint.iacr.org/2002/112). Ruling out $R=\pm A$ in these additions requires [a slightly different argument](writeup/06-exceptions.md#steps-that-add-the-accumulator-twice). It then becomes possible to arrange a comb with no exceptional scalar at all. Most of the layouts given as files have no exceptional scalar, by this or [other means](writeup/06-exceptions.md#removing-the-exceptional-scalar) ([Lean](proofs/NistP/Scalar/CombInstances.lean)), and [no comb](writeup/06-exceptions.md#implementation) that our key generation and signing run on has one. Details are in [Chapter 5](writeup/05-fixed-base.md).

## Doubling with the tangent

A windowed variable-base multiplication spends around two thirds of its time in a chain of doublings, 378 of them for P-384 and 516 for P-521 with six-bit windows. In the standard formula, two of the eight multiplications are spent recomputing $3x^2+a$, the numerator of the tangent slope, even though the previous step can supply this value. Suppose the curve is $y^2=f(x)$ and $\ell$ is the tangent at $P=(x,y)$, of slope $\lambda$, which meets the curve again at $-2P=(x',-y')$. Then $f(T)-\ell(T)^2=(T-x)^2(T-x')$, and taking the derivative at $T=x'$ yields

```math
f'(x')=d^2-2\lambda y', \qquad d=x-x'.
```

Equivalently, $(\lambda+\lambda')\cdot 2y'=d^2$ with $\lambda'$ the slope at $2P$. The identity is used in the ladders of [Kim et al.](https://eprint.iacr.org/2017/669) and [Hamburg](https://eprint.iacr.org/2020/437). Our doubling uses it to carry $L=(3x^2+a)Z^4$ in addition to $X=xZ^2$, $N=2yZ^3$ and $Z$, which we call tangent coordinates:

```
g  = N²          v  = g·X          D = 3v − L²
X' = L² − 2v     N' = 2L·D − g²
L' = D² − L·N'   Z' = N·Z
```

The result is $2P$ ([Lean](proofs/NistP/Formulas/Overview.lean); in [chapter 2](writeup/02-doubling.md#tangent-coordinates) the signs of $D$, $N'$ and $Z'$ are reversed), obtained with eight multiplications, the same number the standard formula uses. But because $N'$ and $L'$ are each a difference of two products, the formula needs six modular reductions, not seven. No curve coefficient enters it either. As a result, the precomputed table for $P$ can stay at the scale at which it was computed, without an inversion, a technique also found in [Fay](https://eprint.iacr.org/2014/1014) and libsecp256k1. Mixed additions can [update $L$](writeup/03-addition.md#mixed-addition-with-the-tangent-update) through this identity with no more than two additional multiplications. Related to this are the modified Jacobian coordinates of Cohen, Miyaji and Ono, which carry $aZ^4$, and the doubling of [Al Musa](https://dc.uwm.edu/etd/1970), which carries the slope.

As $L^2$ and $D^2$ are computed anyway, the two products in $N'$ can be merged:

```
N' = (L + D − g)·(L + D + g) − L² − D²
```

The cost becomes 4M + 3S. The standard formula with $a=-3$ needs 3M + 5S. It matters that $L$, $g$ and $D$ have different weights: a division-free program that reads only $X$, $N$, $L$ and $Z$, works on all curves at once and adds only terms of equal weight needs eight multiplications for these four outputs ([Lean](proofs/NistP/Formulas/LowerBound/HomogeneousScaled.lean), [scope](writeup/D-bounds.md#homogeneous-programs)). Under the conditions of [appendix D](writeup/D-bounds.md#seven-multiplications), seven is the optimum for division-free programs on this state, both over all curves at once (Lean, for [polynomials](proofs/NistP/Formulas/LowerBound/Seven.lean) and [points](proofs/NistP/Formulas/LowerBound/Points.lean)) and on P-384 and P-521 ([Lean](proofs/NistP/Formulas/LowerBound/CurveSevenScales.lean)). In scalar test kernels (formulas timed in isolation) on x86-64 the seven-multiplication form is quicker on P-521, whereas on P-384 the extra additions leave the eight-multiplication form level or ahead ([measurements](writeup/02-doubling.md#comparison-and-measurements)).

## Doubling in two rounds

Each doubling in either form above needs [three rounds](writeup/02-doubling.md#four-lanes). Any polynomial that two rounds of multiplications produce has degree at most four in the state, and rescaling the input of a doubling by $u$ rescales its output by $u^4$. Those two facts make a two-round formula natural when every coordinate has weight one. Slopes have weight one, as does a difference of $x$-coordinates divided by a slope. The $x$-coordinates of $P,2P,4P$ are $x_0,x_1,x_2$, the tangent slopes at $P$ and $2P$ sum to $\sigma$, and we set

```math
t=\frac{x_0-x_1}{\sigma},\qquad e=\frac{x_1-x_2}{\sigma}.
```

For $P$ of order greater than four, the projective point $(\sigma:t:e)$ determines the curve up to isomorphism together with $\pm P$ ([Lean](proofs/NistP/Formulas/Overview.lean)), and we give this space the name slope plane. As a parametrization of curves with a marked point, it has a history reaching back to [Greenhill](https://zenodo.org/records/1924909) (1894) and [Levi](https://archive.org/details/attidellarealeac43real) (1908). The tangent identity gives $2y(2P)=\sigma t^2$, and following the tangent at $2P$ gives $2y(4P)=\sigma F$ with $F=\sigma e-(t+e)^2$, from which the next state has $\sigma'=\sigma e^2/F$ and $t'=F/e$ ([derivation](writeup/02-doubling.md#derivation)). After clearing denominators and introducing $w=t+e$, a doubling becomes

```
round 1    e²            σ·e         w²          t²
           F = σe − w²
round 2    σ' = e²·σe    t' = F·F    H = t²·F    η' = η·F
           w' = H − σ'   e' = w' − t'
```

with $\eta$ gathering what is needed to recover the scale at the end ([chapter 2](writeup/02-doubling.md#recovering-the-scale)). The cost is two full rounds plus three subtractions, and no constants appear (Lean, for the [result](proofs/NistP/Formulas/Doubling/PlaneDblW4m4s.lean) and the [rounds](proofs/NistP/Formulas/Schedules.lean)). No division-free formula of any width that is an identity on the curve averages fewer than two rounds per doubling across a long chain (Lean, from states of [polynomials](proofs/NistP/Formulas/LowerBound/Levels.lean) and of [quotients](proofs/NistP/Formulas/LowerBound/Quotients.lean); [scope](writeup/D-bounds.md#two-rounds)). Apart from points whose order divides 6 or 8, the formula does not fail.

No addition law in this representation is known to us, and conversion in either direction costs [a dozen or so multiplications](writeup/02-doubling.md#entry-exit-and-overhead). [Open questions](writeup/15-worth.md#open-questions) include whether some model has both a doubling in two rounds of four and an addition.

## Variable-base multiplication

To make use of the slope plane, we reorder the computation so that most doublings occur consecutively, without interruption; the reordered computation is a comb whose tables are built at run time. Such combs can be traced to Pippenger, and Schroeppel and Beaver also do the doublings first.

The method that the C, Rust and Go implementations share is the simplest form, with [one sign per base](writeup/04-variable-base.md#one-sign-per-base). It uses six bases, reached by doublings in the slope plane and each carrying a single sign, and one table that holds 32 of their signed sums. Up to sign, every column is then one entry $T$ of the table. The chain is a sequence of steps $2R+T$, each obtained from [the parabola](writeup/03-addition.md#addition-through-a-parabola) tangent at $R$ through $T$, as Costello and Lauter suggest. Our step uses [17 multiplications in five rounds](formulas/catalogue/lanes/step-5r4.formula), or six rounds where three products run in parallel on AArch64 (18 multiplications in Go). With the chain started at $2P$, [no scalar is exceptional](writeup/06-exceptions.md#starting-from-2p) in the range $`0<k<n`$ ([Lean](proofs/NistP/SmallBase/Math/Rows.lean)). The doubling formula is applied exclusively to the public input point, and [the formulas of the group law](writeup/A-lifting.md#the-c-and-rust-implementations) for both curves fit in [276 lines of C](code/small/c/formulas.c).

Wider digits remove additions from the chain. [The routine for P-384 with IFMA](code/small/gen/split384.go) first computes $2^{96}P$, $2^{192}P$ and $2^{288}P$ in the slope plane (288 doublings, and two more for the table of the last base), builds a small table for each of the four bases, and evaluates the rest as a comb with 24 columns of four-bit signed digits. Each column sum can be formed without the others, and all of them are computed in parallel before a short chain of 92 doublings outside the plane joins them. For a point $P\ne O$ on the curve, which the code checks and which then has order $n$, the exceptional-case analysis applies here as well and leaves one exceptional $K$, at which the result is twice either operand of the last addition ([Lean](proofs/NistP/Scalar/SplitMul.lean)) and is [selected by a mask](writeup/06-exceptions.md#selecting-the-result). Whether this pays depends on the core. C and Rust choose the routine on Sapphire Rapids, where the shared method takes [13% longer](bench/ablations/shapes/README.md). On Granite Rapids the shared method runs with [the fences](code/small/MACHINE.md#settings-by-core) but the routine does not use them; the shared method takes 7% longer than the routine, and with the fences switched off the two take the same time. C and Rust keep the shared method on that core, where the fences lower the cost of calls 3 ms apart while a shell loop runs on the sibling thread. On Ice Lake and Zen 4 the times of the two agree to within 2.5%, and on Zen 5 the shared method is faster.

<img src="figures/00-plan.png" width="540" alt="The usual windowed chain of 378 doublings and 63 additions, and the reordered computation: 288 doublings in the slope plane, 72 additions in parallel, and a chain of 92 doublings and 23 additions.">

The other routines for $[k]P$ on secrets use a windowed chain, either over [one table](writeup/04-variable-base.md#single-table-windowed-method) or with [paired windows](writeup/04-variable-base.md#paired-windows) (the points of two neighbouring digits are summed off the chain), and perform their doublings in forms that carry the tangent. [Ten other methods](code/small/C.md#other-methods-and-layouts) run such doublings as bytecode on every backend, in all three layouts (one table, paired windows and the comb with four bases).

## Contribution of each technique

Each row of the table replaces a technique with the standard alternative in [otherwise comparable code](bench/ablations/README.md) and reports how much slower a whole operation becomes in back-to-back calls on Ice Lake, Granite Rapids and Zen 4 ([ratios](bench/results/ratios.txt), [summary](bench/ablations/results/summary.csv)). Costs are counts of multiplications unless the cell says otherwise, and XYZZ coordinates store $Z^2$ and $Z^3$ instead of $Z$. All rows come from *experiments*, programs that are tested and timed but are not part of the implementations.

| technique | cost | standard alternative | slowdown without it | measured on |
|---|---|---|---|---|
| [tree of eight points](writeup/03-addition.md#levels-and-trees) | [50](formulas/catalogue/common/tree-8.formula) | 72 (66 in XYZZ) | 15–23% (11–16% in XYZZ); 10–23% if trees have no dedicated assembly | [key generation](bench/ablations/programs/README.md) as bytecode on both curves; IFMA, scalar assembly and portable C |
| trees with [doubling as two sums](writeup/03-addition.md#doubling-as-two-sums) | [39](formulas/catalogue/common/column-4-prepared-31m8s.formula) per column | 52 | 17–34% (11–23% in XYZZ) | key generation as above, on four tables; scalar assembly and portable C |
| [signed odd digits](writeup/06-exceptions.md#the-odd-digit-lemma) | incomplete formulas | complete formulas | [71–79%](writeup/15-worth.md#incomplete-formulas), including the next row | whole $[k]P$ [in scalar code](bench/ablations/scalar/README.md) |
| [tangent coordinates](writeup/02-doubling.md#seven-multiplications) | [7](formulas/catalogue/doubling/dbl-tangent-4m3s.formula) or 8, six reductions | 8, seven reductions, inverted table | 7–13% | the same, best form for each curve |
| [slope plane](writeup/02-doubling.md#the-slope-plane) | [2 rounds](formulas/catalogue/doubling/plane-dbl-w-4m4s.formula) | one six-bit table; doublings on the chain, with one element across the lanes | 12–16% | [ECDH on P-384](bench/ablations/shapes/README.md) from the routine's kernels, in four lanes |

The slope plane is not the fastest choice everywhere. For P-384 in four lanes, the fastest layout without a run-time comb that we measured, four merged digits, is 9–11% slower (6% on Sapphire Rapids). On P-521 with IFMA, however, the routine with paired windows, whose chain also spreads one multiplication across the lanes, is faster than the shared method on Sapphire, Emerald and Granite Rapids, narrowly faster on Zen 4, and slower on Ice Lake and Zen 5 ([chapter 4](writeup/04-variable-base.md#comparison-of-the-layouts), [appendix E](writeup/E-results.md#routines-against-programs)).

[Chapter 3](writeup/03-addition.md) also covers two methods that run only in experiments or test kernels: sequential additions at nine multiplications each, and three-point addition $A+B+C$ following Costello and Lauter, which sums eight points with [47](formulas/catalogue/common/tree-8-47.formula) multiplications but needs more field additions.

The remaining speedup comes from field arithmetic (chapters [9](writeup/09-field-scalar.md) and [10](writeup/10-field-vector.md)), instruction orders found by timing ([12](writeup/12-search-measure.md)), [batched table scans](writeup/05-fixed-base.md#batched-table-scans), a variant of [Bernstein and Yang's](https://eprint.iacr.org/2019/266) inversion whose step bound is proved ([7](writeup/07-inversion.md#step-bounds)), and variable-time techniques for verification. These include per-key tables, which in C speed up repeated verification by a factor of about three to five ([8](writeup/08-verification.md#per-key-tables)).

## Implementations and performance

The [C implementation](code/small/C.md) writes the group law as fixed programs for a [bytecode interpreter](code/small/MACHINE.md) with 33 instructions. A *backend* is that interpreter for one kind of multiplier, and thirteen backends, counting those for each curve separately, are written in assembly. The Rust implementation is a port of the C implementation and shares this assembly. The [Go implementation](go/README.md) follows the shared method and has its own assembly of 21,000 lines, most of which is generated. [An overview](code/small/README.md) sets the three side by side.

The C code has 5,000 lines; about 1,400 of them are for the further calls and the other methods, and 320 of them are generated. The shared assembly for x86-64 and AArch64 has about 212,000 lines, counting tables, and three fifths of these lines are in the sixteen routines. It is written by a [generator](code/small/gen/README.md) of 34,400 lines. The assembly is meant to be read in parts: a curve on a given core needs one backend and at most three routines, and for each routine, its digits, its formulas and the argument on exceptional cases are given at the head of its generator file. The routines are tested against the programs as their reference. Two of the routines, those for verification on P-384 on Zen 2 and Zen 3, multiply in floating point and receive only public data.

The baselines are AWS-LC 5.12 and [Verified Garbage](https://github.com/pyca/verified-garbage) at commit f1d1d33 (release 0.1.1 [differs from it by at most 3%](writeup/E-results.md#baselines-and-conditions) in back-to-back ECDH and verification). In these comparisons all sides run their assembly, ours through the C, Rust or Go interface; portable code has [its own rows](bench/results/SUMMARY.md). A P-384 ECDH takes 119 µs in AWS-LC, 35 µs in the Go implementation and 32 µs in the C implementation, as measured in one process on a Granite Rapids host (run *three* of [small.csv](bench/results/small.csv)). The table lists speedups over AWS-LC for back-to-back calls. Each entry is a range across both curves and five cores with IFMA (Sapphire, Emerald and Granite Rapids, Zen 4 and Zen 5). The table's Go times come from separate processes and [exclude](writeup/E-results.md#the-go-implementation) the cost of entering Go from the benchmark.

| implementation | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| Verified Garbage | 3.3–5.3 | 2.1–2.9 | 4.2–6.6 | 2.8–3.8 |
| Go implementation | 4.4–6.8 | 2.7–4.0 | 4.7–9.0 | 3.4–5.0 |
| C implementation | 6.0–10.7 | 3.4–5.3 | 6.4–12.6 | 4.2–7.2 |

The C implementation's ECDH speedups over AWS-LC are 1.7 to 3.4 on six cores that lack IFMA (Cascade Lake, Zen 3, Neoverse N1, V1, V2 and N3). In back-to-back calls on these eleven cores and Ice Lake, it is faster than that commit of Verified Garbage in all four operations on both curves; the speedups range from 1.3 to 3.7, with a median of 1.74. Per-core results are collected in [appendix E](writeup/E-results.md#comparison-with-other-libraries).

## Verification

Proofs in Lean cover the main mathematical results and the assembly of the functions and builds named below. The C, Rust and Go sources have partial proofs, and compiled code is tested. The scope is outlined in [the README of the proofs](proofs/README.md), and [SOUNDNESS.md](SOUNDNESS.md) states the claims with their assumptions and limits and explains how to check them.

*Mathematics.* The formulas of the catalogue, the lower bounds stated earlier, the recoding lemma and the [layout checker](writeup/06-exceptions.md#the-layout-checker) are proved using only Lean's standard axioms ([list of theorems](proofs/THEOREMS.md)).

*Assembly.* Verified checkers cover the default ELF build of the assembly shared by C and Rust at each call that the four operations make, routines included. They also cover Go's assembly routines for arithmetic on [listed arguments](proofs/NistP/GoSmall/Asm/README.md#theorems) in [the default Linux build](SOUNDNESS.md#go-implementation). Under [conditions on the call](SOUNDNESS.md#assumptions), the covered code is memory-safe and returns the specified result, and on private keys and nonces its control flow and addresses are data-independent. In those calls the shared assembly also clears the registers and memory given in the statements; Go instead zeroes the registers in [separate routines](proofs/NistP/GoSmall/Asm/README.md#clearing-and-properties-of-the-text). For the two routines in floating point the theorems cover results and memory.

*Processor model.* These theorems are stated in [the model](proofs/README.md#the-processor-models) of x86-64 and AArch64 from note 000015, which is trusted and tested against real hardware. On the encodings that its decoders read, the model is proved to refine patched versions of two public models written in Sail, though not for timing or [other points](../000015-processor-model/lean/sail/README.md#what-is-not-proved). For Go's assembly routines (except one loop of stores and the two that identify the core) and for the calls of the shared assembly named above, routines included, the guarantees on results, accesses and most clearing are [carried over](proofs/sail/README.md) to these versions under [assumptions on the system](../000015-processor-model/lean/sail/README.md#assumptions). The record of this transfer [joins two builds](proofs/sail/README.md#checking) by hashes that compiled code compares.

*Sources.* The theorems are about source text, LLVM IR or a translation into Lean, in the form that the tools read, and [a table](proofs/README.md#what-is-proved) gives the main conditions.

- *C.* Results of the four operations, with and without stored tables for a key or a peer's point, are proved for all processor features, digest lengths and offsets of the caller's scratch memory. Each function's proof holds under one compiler's switches, with the output apart from the inputs. Each call of the assembly is replaced by a *stand-in*, a function that has the properties proved for the call, and in [listed cases](SOUNDNESS.md#c-and-rust-implementations) runs of the processor model replace the stand-in. The portable C, which runs where the assembly does not, is covered in part: the results of these calls are proved for all cases in the x86-64 build without assembly, under gcc's switches and for digests at least the size of the group order (66 bytes on P-521, more than SHA-512 gives), and otherwise in listed cases.
- *Rust.* The same results are proved for all inputs under [the listed premises](SOUNDNESS.md#c-and-rust-implementations), on the translation of the source by Charon and Aeneas, both of which are trusted. The translation's theorems do not cover `store_bypass` (which allows or disables speculative store bypass), the formatting of values as text, or feature detection, which has [theorems on LLVM IR](SOUNDNESS.md#c-and-rust-as-text-or-ir) for Linux.
- *C and Rust.* [Constant time and the clearing of objects in memory](SOUNDNESS.md#timing-and-clearing-in-c-and-rust) around the assembly are proved with a stand-in, for calls that return and [within limits](SOUNDNESS.md#limits-for-the-c-and-rust-implementations).
- *Go.* For most exported functions, results are proved down to the assembly, and constant time is proved for each layer separately. The theorems hold [within limits](SOUNDNESS.md#limits-for-the-go-implementation), for digests of 128 bytes or fewer, for key generation that finds a key within [three random draws](SOUNDNESS.md#t8-step-bounds-fuel), and for calls with [a function set by the hook `AroundSecrets`](SOUNDNESS.md#go-implementation), which the package calls before and after work on a key. By default none is set, and for that case the theorems cover only the two functions that would call it, `pin` and `unpin`.

*Beyond the four operations.* The [further calls](SOUNDNESS.md#further-calls) and the [other methods and layouts](SOUNDNESS.md#other-methods-and-layouts) are proved in part. On the assembly, the further calls are proved for all inputs on every backend but one (mulx, in general registers of x86-64, on P-521), and the methods on AArch64. In the translated Rust both are proved for all inputs, given correct stored multiples of a key. With assembly, the results in Rust of the further calls, and those under a method on x86-64, have its contract as a premise. The C is proved largely in listed cases, and its call for batches is tested. The layouts are also proved largely in listed cases, except in Rust, where they are proved for all inputs on the premise that the assembly keeps its contract. [Theorems](proofs/NistP/Small/Extra/Standards.lean) tie the specifications of the further calls to SEC 1, apart from those of stored multiples and batches and Rust's own forms of the verdicts. The experiments, the test kernels and the C code of the example Schnorr scheme, except for [most of its hash function](SOUNDNESS.md#mathematics), are tested.

*Trusted.* The theorems on code trust:

- the specifications, parsers, assembler, linker, disassembler and [our scripts around them](SOUNDNESS.md#t5-from-assembly-text-to-bytes), and the premise that real calls are among the runs these theorems admit;
- the stand-ins that remain in [the C and Rust proofs](SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations);
- in [the Go proofs](SOUNDNESS.md#t12-interface-between-layers-in-the-go-implementation), the definitions that join the layers, a few stand-ins, [parts of the standard library](SOUNDNESS.md#a5-hashes-and-random-bytes-are-good) such as SHA-2 and, for timing, a table of names, sizes and overlaps that ties the layers.

Lean's kernel evaluates every check that underlies the theorems on the implementations, but compiled code [parses C and LLVM IR into the statements](SOUNDNESS.md#t7-parsers-of-c-llvm-ir-and-go) and [prepares other texts that they name](SOUNDNESS.md#t2-compiled-evaluation), and Go code passes through the Go front end and our printers. The only result cited in the chapters that also [trusts Lean's compiler](SOUNDNESS.md#t2-compiled-evaluation) is the exact step count of the inversion at 384 bits, which is marked Lean°.

## Timing on real processors

Real processors behave in data-dependent ways that the models miss. Measurements in [chapter 13](writeup/13-constant-time.md) find loads and multiplications whose timing changes with the data. The change is tens of cycles or more in test loops. In real calls it is a few cycles, up to 11 cycles in the portable C. Inputs can also differ in a way particular to [a single process](bench/ct/README.md#single-processes) and its placement of code, stack and heap. Such differences reach 15 cycles r.m.s. in Go, 30 in the portable C and 57 in the portable Rust. The measurements also find data-dependent prefetchers. We have not built a key recovery on any of these effects. The shared assembly follows coding rules that remove the effects of loads and multiplications in our measurements. [A few small differences](writeup/13-constant-time.md#timing-tests), in signing by the C and Rust implementations on Zen 5 and in the Go implementation, remain unexplained, like most of the larger differences in single processes. Users should keep the following in mind.

| processor | effect | mitigation |
|---|---|---|
| Ice Lake, Zen 3 to 5 | some loads have data-dependent timing | use the assembly, which follows [rules on loads](writeup/A-lifting.md#rules-on-loads). Compiled code, including the Go code between Go's assembly routines, offers no such guarantee. Disable speculative store bypass for compiled code on Ice Lake and for Go on Zen 3 and Zen 4, where it removes part of the differences (for Go, [around each call or for the whole process](go/README.md#disabling-speculative-store-bypass)). On Zen 3 and Zen 4, the portable C and Rust show more differences when speculative store bypass is disabled, both in tests on classes of special secrets and in long series on random ones |
| Ice Lake | vector integer multiplications have data-dependent timing | use the calls of the implementations, in which the shared assembly sets MXCSR to 0x1fbf between fences (the Go implementation sets the flags, then issues a fence and leaves the flags set); a routine that is called directly or copied into another library, or code that a compiler has vectorized, needs [the same guard](writeup/13-constant-time.md#mxcsr-dependent-timing) |
| Granite Rapids, Emerald Rapids | what appears to be data-dependent prefetching | disable speculative store bypass, preferably for the whole process; in the C and Rust implementations, [`fastp_store_bypass`](code/small/README.md#what-the-caller-does) (`store_bypass` in Rust) disables it for the calling thread and for whatever that thread starts, on Linux and Android |
| Apple M2 | data-dependent prefetcher that stays on even when DIT (the Arm mode bit in the next row) is set; a peer that supplies a chosen point can tell apart classes of long-lived ECDH keys | the C, Rust and Go implementations keep the multiples of an ECDH peer's point at a [random scale](writeup/04-variable-base.md#random-scale) (supported by measurement, on this core of C and Rust, and not by proof; in C and Rust the caller must supply a fresh random seed for each call and must leave the detected processor features unchanged) |
| Neoverse V1, V2, N3, Apple M2, M4 | code that runs without DIT, the mode under which Arm lists instructions as data-independent in time | set DIT for work on secrets; the C, Rust and [Go](go/README.md#secrets) implementations set it for keys and nonces when the system reports it, under [the rules for callers](writeup/A-lifting.md#processors) ([details](writeup/13-constant-time.md#dit-and-landing-pads-on-arm), including the input classes and detection limits of our tests with the bit set) |

Per-key tables are not validated and must be integrity-protected. In the C and Rust implementations the same applies to the structure that holds a curve's programs and its tables of $G$, to the programs and stored multiples of the further calls, and to the [stored peer tables](writeup/04-variable-base.md#stored-peer-tables) for an ECDH peer's point; the peer tables must also be kept secret.

Wide vector code has costs outside the call. It can [lower the clock](writeup/11-machine.md#frequency-levels) for the work that follows it, and Ice Lake powers down its wide vector units once they have been [idle for about 0.7 ms](writeup/11-machine.md#power-down-and-warm-up-of-wide-units). On that core, for infrequent calls with an idle sibling thread, the 128-bit backend ifma128 is the better choice unless the curve is P-384 and other code keeps the wide units in use. Under [some loads](bench/clock/README.md#calls-among-other-loads) on both threads of a core, such as TLS records on Emerald Rapids, the drop of the clock can cancel the advantage of the wider backend ifma over AWS-LC. In that case ifma128 is also the cheaper choice for ECDH and verification, but where the clock does not drop it is the more expensive choice. The caller selects ifma128 with `FASTP_NARROW`. The [integration guide](writeup/A-lifting.md#caller-responsibilities) discusses these points and [how to choose a backend](writeup/A-lifting.md#register-width-and-call-rate).

## Contents

- Formulas: [1 problem and cost model](writeup/01-problem.md), [2 doubling](writeup/02-doubling.md), [3 addition](writeup/03-addition.md)
- Scalar multiplication: [4 variable base](writeup/04-variable-base.md), [5 fixed base](writeup/05-fixed-base.md), [6 exceptional cases](writeup/06-exceptions.md), [7 inversion](writeup/07-inversion.md), [8 verification](writeup/08-verification.md)
- Field arithmetic and hardware: [9 scalar](writeup/09-field-scalar.md), [10 vector](writeup/10-field-vector.md), [11 microarchitecture](writeup/11-machine.md), [12 search and measurement](writeup/12-search-measure.md)
- Assurance: [13 constant time](writeup/13-constant-time.md), [14 proofs and tests](writeup/14-assurance.md), [15 comparison and open questions](writeup/15-worth.md)
- Appendices: [A integration guide](writeup/A-lifting.md), [B formulas](formulas/), [C other approaches](writeup/C-dead-ends.md), [D lower bounds](writeup/D-bounds.md), [E results](writeup/E-results.md), [F glossary](writeup/F-glossary.md), [G prior work](writeup/G-prior-work.md)
- [Proofs](proofs/), [benchmarks](bench/), [experiments](bench/ablations/README.md), [an example Schnorr scheme](examples/schnorr/README.md), [arguments and searches](writeup/arguments/README.md), [short programs](writeup/programs/README.md), [figure sources](figures/README.md), [concept map](map/README.md)
- [Note 000016](../000016-fast-hash-to-group-p384-p521/README.md) hashes to both curves and builds on these methods, step bounds and semantics of C

## Checking

```
./check.sh quick    # without Lean: links, generated formula and layout files, tests of the C implementation and its assembly
./check.sh one      # one theorem from source
./check.sh full     # quick, then the other checks of C and Rust, the Go implementation, the example, the experiments, the programs behind the text, the formulas, all proofs
./check.sh mutants  # after full: faults injected into code, proofs, models, formulas and tools, which have to be refused
./check.sh timing   # secrets followed instruction by instruction in C and Rust, what calls and signals leave, then the timing test with its controls on C and Rust as detected and one backend of Go
```

The last line reads PASS, FAIL or INCOMPLETE. The tools are listed in [REQUIREMENTS.md](REQUIREMENTS.md); [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) gives the main steps of tests and proofs and what they cost.
