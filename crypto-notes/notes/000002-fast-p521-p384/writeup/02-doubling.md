# 2. Doubling

A variable-base multiplication $[k]P$ performs several hundred doublings, and each one depends on the one before it. We present two faster doublings here. Neither formula involves a curve coefficient, so both also work on short Weierstrass curves other than P-384 and P-521, over any field whose characteristic is neither 2 nor 3. If the second is used, recovering the point at the end [needs $a\ne0$](#recovering-the-scale).

- [Tangent coordinates](#tangent-coordinates) store the numerator of the tangent slope as a fourth coordinate, updated at each step from the previous one. A doubling costs six modular reductions (one for each sum of products) and eight multiplications, and the number of multiplications can be [brought down to seven](#seven-multiplications). The standard formula for $a={-3}$, by comparison, needs seven reductions and eight multiplications. There are no exceptional inputs, and doublings can be interleaved with additions.
- [The slope plane](#the-slope-plane), designed for vector code, represents the point and its curve by three values that each scale like a slope. Each doubling consists of two [rounds](01-problem.md#cost-of-a-formula) of four independent multiplications, as on an Edwards curve, while the usual formulas need three rounds in four vector lanes. This doubling breaks down only at the point at infinity and at [points of a few small orders](#the-doubling-formula), which our curves do not have. As no addition law in the slope plane is known to us, we use it for long chains of consecutive doublings.

Each formula has a proof in Lean. For the counts there are proofs of optimality in restricted models, set out in [appendix D](D-bounds.md), namely of seven multiplications and six reductions [for the state $(X,N,Z,L)$ of tangent coordinates](#weights-and-lower-bounds) and of two rounds [averaged over a division-free chain](#lower-bound-on-rounds).

Which formula is fastest depends largely on how many multiplications the code performs in parallel, and the margin is large only when that number is four. We [benchmarked](#comparison-and-measurements) single doublings, run in a loop as [test kernels](01-problem.md#implementations), on Ice Lake, Granite Rapids and Zen 4. On P-384 with IFMA-256 (the 52-bit vector multiply-add in four lanes), where the slope plane computes four multiplications in parallel, the best other form timed beside it is 15 to 17% slower. With two in parallel, the leading forms are within about 7% of each other. For scalar code, the best of the standard and modified Jacobian doublings is 9 to 12% slower on P-384 than the eight-multiplication doubling in tangent coordinates, and 7 to 8% slower on P-521 than the seven-multiplication one. [Chapter 15](15-worth.md#variable-base-multiplication) gives the gains for complete calls, which run from input bytes to output bytes and include tables and inversion.

Both doublings run in our code ([below](#implementation)). The [shared method](01-problem.md#implementations) of the C, Rust and Go implementations doubles in the slope plane. The routines that compute a whole $[k]P$ in assembly on some cores double in tangent coordinates wherever additions come between the doublings.

## Forms and costs

M denotes a multiplication of field elements and S a squaring, and squarings are included in counts of multiplications. [Chapter 1](01-problem.md#cost-of-a-formula) defines reductions, rounds and lanes. Names used in programs are local. Following the [conventions](01-problem.md#notation-and-conventions) of [this note](../README.md), a link labelled "Lean" leads to a theorem.

The forms of this chapter and their costs are tabulated below ([program](programs/doubling_counts.py), [output](programs/out/doubling_counts.txt)). Counts with a half are averages over two doublings. Under "linear" are the additions, subtractions and small multiples of the programs as printed or linked, ignoring [the sign of $Z'$](#tangent-coordinates). Rounds are counted for four lanes and a long chain of doublings. The final column tells whether additions can go between the doublings.

| form | cost | reductions | linear | rounds | additions possible |
|---|---|---|---|---|---|
| [standard](../formulas/catalogue/standard/dbl-jac-3m5s.formula), $a={-3}$ | 3M + 5S | 7 | 12 | 3 | yes |
| [modified Jacobian](../formulas/catalogue/doubling/dbl-modified-4m4s.formula) | 4M + 4S | 8 | 8 | 3 | yes |
| [tangent, eight multiplications](#tangent-coordinates) | 4M + 4S | 6 | 7 | 3 | yes |
| [tangent, first seven-multiplication form](#seven-multiplications), one multiplication saved in $N'$ | 4M + 3S | 6 | 10 | 3 | yes |
| [tangent, $Z$ updated every second doubling](#other-seven-multiplication-forms) | 2.5M + 4.5S | 6 | 18 | 3 | yes |
| [tangent, two-lane form](#two-lanes) | 2M + 6S | 6 or 7 | 15 | 4 in two lanes | yes |
| [five-round double doubling](#four-lanes): two tangent doublings in five rounds | 5.5M + 3S | 7 | 9 | 2.5 | yes |
| [slope plane](#the-slope-plane) | 4M + 4S | 8 | 3 | 2 | no |

## The tangent identity

One can recover the numerator of the tangent slope at a point, without the curve coefficients, from the line used by the addition or doubling that produced the point. Consider the curve $y^2=f(x)=x^3+ax+b$. The tangent at a point has slope $f'(x)/2y$; a direct computation of its numerator $f'(x)=3x^2+a$ requires a squaring and the coefficient $a$. A line $y=\lambda x+m$ intersects the curve in three points, and

```math
f(T)-(\lambda T+m)^2=(T-x_1)(T-x_2)(T-x_3).
```

If $(x_3,y_3)$ denotes the sum of the first two points, then $y_3=-(\lambda x_3+m)$. Differentiation at the third root yields the tangent identity

```math
f'(x_3)=(x_3-x_1)(x_3-x_2)-2\lambda y_3 .
```

On the left stands the numerator of the tangent slope at the new point. On the right are only differences of $x$-coordinates, the previous slope and the new $y$, each of them already computed by that addition or doubling; the coefficients $a$ and $b$ are absent.

In a doubling, $x_1=x_2=x$. Put $2P=(x',y')$ and $d=x-x'$, and take $\lambda'$ to be the slope of the tangent at $2P$; the left side is then $2y'\lambda'$. The identity ([Lean](../proofs/NistP/Formulas/Overview.lean), `next_tangent`) reduces to $(\lambda+\lambda')\,2y'=d^2$. Denote by σ the sum $\lambda+\lambda'$ of consecutive tangent slopes.

<img src="../figures/02-line.png" width="540" alt="A curve with the tangent at P, of slope lambda, which meets the curve again at minus 2P, a distance d to the left. There sigma is marked as lambda plus lambda prime, where lambda prime is the slope of the tangent at 2P. The chord from minus 2P to 2P has length 2y prime. Below, the cubic f minus the line squared touches zero under P and crosses zero under 2P with slope d squared. At the bottom a rectangle sigma by 2y prime and a square d by d have the same area, illustrating the tangent identity for a doubling; no curve coefficient enters.">

*Figure 2.1. The tangent at P meets the curve again at −2P; with 2P = (x′, y′), d = x − x′ and σ = λ + λ′, the tangent identity reads σ · 2y′ = d².*

The identity is elementary and appears in the ladders of Kim, Choe, Kim, Kim and Hong ([2017/669](https://eprint.iacr.org/2017/669)) and of Hamburg ([2020/437](https://eprint.iacr.org/2020/437), Theorem 1). On binary curves, λ-coordinates ([2013/131](https://eprint.iacr.org/2013/131)) replace $y$ by a slope, which they update through its analogue in characteristic 2.

## Tangent coordinates

A doubling in 4M + 4S with six reductions follows from updating the numerator through the tangent identity; it needs no curve coefficient and has no exceptional input.

We work in Jacobian coordinates, $x=X/Z^2$ and $y=Y/Z^3$, and set $N=2Y$. The tangent has slope $L/(NZ)$, whose numerator is $L=3X^2+aZ^4$. In the standard doubling, $L$ is computed afresh at each step. For $a={-3}$ it factors as $3(X-Z^2)(X+Z^2)$, and the doubling costs 3M + 5S (`dbl-2001-b` in the Explicit-Formulas Database; see [2007/455](https://eprint.iacr.org/2007/455)).

Tangent coordinates $(X,N,Z,L)$ carry $L$ along as a fourth value and update it through the tangent identity. The double is represented at the new scale $Z'={-N}Z$, and we define $D={-d}Z'^2$. After multiplication by $Z'^4$ the identity reads $L'=D^2+LN'$, which leads to the doubling

```
g = N²      v = g·X     A = L²      D = A − 3v
X' = A − 2v             N' = 2L·D + g²
Z' = −N·Z               L' = D² + L·N'
```

In the top line, at the new scale, $v$ is the old $x$-coordinate, $A$ the square of the slope and $D$ the difference of $x$-coordinates. $X'$ represents the familiar $x'=\lambda^2-2x$, and $N'$ represents twice $y'=\lambda d-y$. A direct calculation confirms the update of $L$ independently. Substituting $aZ^4=L-3X^2$ gives $3X'^2+aZ'^4=3X'^2+(L-3X^2)N^4$, which, as a polynomial in free $X,N,L$, equals $D^2+LN'$ ([Lean](../proofs/NistP/Formulas/Doubling/DblTangent4m4s.lean)). The curve equation plays no part in this argument. As polynomials, the results agree with those of the standard doubling apart from a sign that $N'$ and $Z'$ have in common.

This form matches the standard doubling in multiplications, at 4M + 4S ([`dbl-tangent-4m4s`](../formulas/catalogue/doubling/dbl-tangent-4m4s.formula)), but fewer of its values are reduced. One reduction suffices for a sum of double-width products. Both $N'$ and $L'$ are sums of two products, while $v$ and $A$ are left at double width until $D$ and $X'$ combine them. The reduced values are six: $g$, $D$ and the four results. The standard doubling reduces seven, and in a restricted model six is [the minimum](#weights-and-lower-bounds) for this state.

The formula contains no curve coefficient. The coefficient $a$ enters only through the first $L$, so a single doubling routine handles every curve, including curves isomorphic to ours. Points that share a common denominator (their scale) are affine points of such a curve ([Lean](../proofs/NistP/Formulas/Frame.lean)), and a table of such points can be used as an affine table without inverting ([chapter 3](03-addition.md#scales-and-isomorphic-curves)). The coordinate $Z$ merely accumulates the product of the successive values of $N$, and no other value depends on it.

Placing the minus sign in $Z'$ keeps $N'$ and $L'$ free of subtractions. The [README](../README.md#doubling-with-the-tangent) gives the doubling with the signs of $D$, $N'$ and $Z'$ reversed ([`dbl-tangent-plus-4m4s`](../formulas/catalogue/doubling/dbl-tangent-plus-4m4s.formula)). That version represents the same point and needs two more subtractions. The sign in $Z'$ can also be dropped, as it is in most of our [routines and other methods](#routines-and-other-methods). The choice $Z'={+N}Z$ gives $-2P$ ([Lean](../proofs/NistP/Formulas/Doubling/DblTangent4m4s.lean), which is stated in this form). The number of steps is public, so the sign is absorbed at a point where a table entry is negated anyway ([Lean](../proofs/NistP/Scalar/WindowChain.lean), `PointChain.run`, with this doubling as [an instance](../proofs/NistP/Scalar/WindowInstance.lean)). Dubois ([2023/939](https://eprint.iacr.org/2023/939)) saves a negation by the same device.

The formula has no exceptional input. In characteristic other than 2 and 3 it is correct for all points, including points of order two and the point at infinity in the form $`(s^2,2s^3,0,3s^4)`$ with $s\ne0$, which it sends to a point of the same form ([Lean](../proofs/NistP/Formulas/DoublingRuns.lean), again for $-2P$).

Additions may be interleaved with these doublings: the doubling immediately preceding an addition leaves out $L'$ ([3M + 3S](../formulas/catalogue/doubling/dbl-tangent-last-3m3s.formula)), and the addition [updates $L$](03-addition.md#mixed-addition-with-the-tangent-update) via the tangent identity. When $a={-3}$, the factorization $L=3(X-Z^2)(X+Z^2)$ cuts the cost of converting from Jacobian coordinates down to [1M + 1S](../formulas/catalogue/doubling/tangent-entry-1m1s.formula).

### Variants and related work

A variant that appears in the measurements below, [`dbl-line-5m3s`](../formulas/catalogue/doubling/dbl-line-5m3s.formula), defers the identity to the following step. Rather than $L$, its state keeps the previous line: the slope of that line and the two differences of $x$-coordinates. It needs 5M + 3S, and [an addition](../formulas/catalogue/addition/madd-line-8m3s.formula) can output this state with no further multiplication. [`dbl-lagged-4m4s`](../formulas/catalogue/doubling/dbl-lagged-4m4s.formula) defers only the product $LN'$, which the following step pairs with $N'^2$. The doubling section of the [formula catalogue](../formulas/catalogue/doubling/README.md) lists every variant, each with its program, cost and theorem.

Carrying a value over from one doubling to the next has a long history. Modified Jacobian coordinates (Cohen, Miyaji, Ono, 1998) keep $aZ^4$ for any $a$ and rebuild $L$ by squaring $X$, for 4M + 4S with eight reductions. The repeated doublings of Itoh et al. (1999; see [2011/338](https://eprint.iacr.org/2011/338)) carry $aZ^4$ likewise, for an equal cost, which falls to [3M + 5S](../formulas/catalogue/doubling/dbl-modified-3m5s.formula) in [2008/051](https://eprint.iacr.org/2008/051) (section 2) and `dbl-2009-bl`. Modified Jacobian coordinates also allow a table over a common denominator, as in Fay ([2014/1014](https://eprint.iacr.org/2014/1014)), though $aZ^4$ must then be recomputed after every addition.

Over prime fields, [Al Musa](https://dc.uwm.edu/etd/1970) (2018) passes the slope from doubling to doubling for 5M + 3S, without using $a$. Tangent coordinates make the tangent identity the update of the state, at 4M + 4S with six reductions.

In affine terms, with $d=x-x'=3x-\lambda^2$, one step along $P,2P,4P,\dots$ is $y'=\lambda d-y$, $\lambda'=d^2/(2y')-\lambda$ and $d'=\lambda^2-2d-\lambda'^2$, the last because $3x'=3\lambda^2-6x=\lambda^2-2d$. The isomorphism $x\mapsto u^2x$, $y\mapsto u^3y$ scales the slope, $d$ and $y$ by $u$, $u^2$ and $u^3$, which gives them weights 1, 2 and 3. With $P$ moved to the origin and its tangent made horizontal, the curve has the Weierstrass coefficients $(a_1,a_2,a_3)=(2\lambda,d,2y)$ and $a_4=a_6=0$; Tate's normal form is this equation scaled to $a_2=a_3$. On $(\lambda,d,y)$, doubling is a rational, weighted-homogeneous map.

## Seven multiplications

One of the eight multiplications can be removed in exchange for three more linear operations. In scalar code on x86-64 the result is faster on P-521 and [not faster on P-384](#cost-in-scalar-code).

Computing $N'=2LD+g^2$ takes two multiplications. Once $u^2$ and $v^2$ are available, the identity $2uv=u^2+v^2-(u-v)^2$ trades a multiplication for a squaring, and $A=L^2$ and $E=D^2$ are computed by the step regardless. It follows that $2LD+g^2=A+E-((L-D)^2-g^2)$, where the bracket, being a difference of squares, needs one multiplication:

```
g = N²      v = g·X     A = L²      D = A − 3v      E = D²
X' = A − 2v             N' = A + E − (L − D − g)·(L − D + g)
Z' = −N·Z               L' = E + L·N'
```

The resulting doubling needs 4M + 3S for any $a$ ([`dbl-tangent-4m3s`](../formulas/catalogue/doubling/dbl-tangent-4m3s.formula), [Lean](../proofs/NistP/Formulas/Doubling/DblTangent4m3s.lean) for $-2P$ as before), with six reductions if $A$ and $E$ stay at double width. Seven-multiplication doublings are familiar for $a=0$ (`dbl-2009-l`), for a final doubling out of modified Jacobian coordinates, and for curves with a point of order two (Pornin, [2020/1558](https://eprint.iacr.org/2020/1558), whose coordinates include a slope too). The form above can be repeated and is valid on any curve ([Lean](../proofs/NistP/Formulas/DoublingRuns.lean), `Tangent.run`).

### Weights and lower bounds

The saving depends on a sum of terms of unequal weight. Multiplying $Z$ by $u$ multiplies $X,N,L$ by $u^2,u^3,u^4$: their weights are 2, 3 and 4. Formulas are usually homogeneous, meaning that each sum adds terms of equal weight. A homogeneous program needs eight multiplications to double free $X,N,L,Z$, that is, on all curves at once, at any polynomial scale of the results ([Lean](../proofs/NistP/Formulas/LowerBound/HomogeneousScaled.lean), [appendix D](D-bounds.md#homogeneous-programs)). For $a={-3}$ only a search over $𝔽_5$ supports the bound.

The factor $L-D-g$ breaks homogeneity, with terms of weights 4, 8 and 6. The product of the two factors has parts of weight 8, 12 and 16. We want the middle part. The outer two are $A$ and $E$, and the step has computed both already. Weights are mixed in the standard doubling too, in $(Y+Z)^2$: there $2uv=(u+v)^2-u^2-v^2$ turns a multiplication into a squaring. The step above uses the same device to remove a multiplication altogether.

Within its model, the formula above is as short as possible. Consider division-free programs that take only $(X,N,Z,L)$ as input and double it on every curve, homogeneous or not and over any denominator. Each of them requires seven multiplications ([Lean](../proofs/NistP/Formulas/LowerBound/Points.lean), for fields of at least 512 elements and of characteristic other than 2 and 3). It also requires six reductions if each sum of products of reduced values is counted as one reduction ([Lean](../proofs/NistP/Formulas/LowerBound/Reductions.lean), in the same characteristics, for identities of polynomials). The same two counts are minimal for a program specific to P-384 or to P-521, which is allowed to use $a={-3}$ and $b$, if that program is correct for every $Z\ne0$ (Lean, for [multiplications](../proofs/NistP/Formulas/LowerBound/CurveSevenScales.lean) and [reductions](../proofs/NistP/Formulas/LowerBound/FixedCurve.lean)).

The bounds say nothing about other states, about several doublings performed together, or, in the case of reductions, about values passed on without reduction. Appendix D states the models and conditions, for [multiplications](D-bounds.md#seven-multiplications) and for [reductions](D-bounds.md#six-reductions).

### Cost in scalar code

Removing the multiplication brings the count of linear operations up from 7 to 10, with $A$ and $E$ held at double width. The limbs of P-521 have spare bits, which makes these sums cheap. Six doublings of P-521 and an addition take 5 to 7% longer with eight multiplications than with seven in test kernels on Ice Lake, Granite Rapids and Zen 4 ([ratios.txt](../bench/results/ratios.txt), row `window-eight`).

For P-384 in full words the outcome differs. In that case the removed multiplication shares a reduction with another multiplication, and the additional sums require carry propagation. On x86-64 this makes the eight-multiplication form faster than the seven-multiplication form, or level with it to about 5%. The routines for $[k]P$ on P-384 in general registers, for [x86-64](../code/small/gen/times384x.go) and for [AArch64](../code/small/gen/times384.go), both use the eight-multiplication form. Limbs of 48 bits have spare bits, and with them the outcome is reversed: in test kernels on four Neoverse cores, eight multiplications take 6 to 12% longer than seven ([arm.csv](../bench/results/tuning/arm.csv)). By the same reasoning, a slow multiplier shifts the balance towards the seven-multiplication form.

The [addition that updates $L$](03-addition.md#mixed-addition-with-the-tangent-update) uses eleven multiplications and leaves the last products of the update to the following doubling, in the [second form](#other-seven-multiplication-forms) below. With it, a five-bit window of $[k]P$ (five doublings and the addition of an affine point) comes to $5\cdot7+11=46$ multiplications. Four standard doublings plus Longa and Miri's double-and-add ([2008/051](https://eprint.iacr.org/2008/051)) require $4\cdot8+18=50$ ([operation counts](programs/out/doubling_counts.txt)).

### Other seven-multiplication forms

Two related forms also have seven multiplications each. From here on, the formula above is the first seven-multiplication form.

The second seven-multiplication form saves the multiplication in $L'$ rather than in $N'$, at the cost of one more linear operation. In the first form, the squaring $E$, the new multiplication and its operands all depend on $D$, and a latency-bound chain offers no other work to fill the delay. Saving the multiplication in $L'$ instead leaves $g^2$ for that purpose. Put $m=LD$ and $N'=2m+g^2$. Then

```math
L'=(D+N')(D-N'+L)-m+N'^2,
```

and $N'^2$ is the $g$ of the next doubling. Its seven multiplications are $g$, $v$, $A$, $m$, $g^2$, this product and $Z'$ ([`dbl-tangent-second-4m3s`](../formulas/catalogue/doubling/dbl-tangent-second-4m3s.formula), with [Lean](../proofs/NistP/Formulas/Doubling/DblTangentSecond4m3s.lean) for $-2P$). A loop can be cut at the two factors, so that their product is computed together with $N^2$ at the start of the next step. The state then holds $U,V,F$ rather than $L=UV-F+N^2$, and each step finishes with $U'=D+N'$, $V'=D-N'+L$, $F'=LD$ ([`dbl-tangent-uvf-4m3s`](../formulas/catalogue/doubling/dbl-tangent-uvf-4m3s.formula), [Lean](../proofs/NistP/Formulas/Doubling/DblTangentUvf4m3s.lean)). The eleven-multiplication addition produces its tangent in this form ([`madd-tangent-7m4s`](../formulas/catalogue/addition/madd-tangent-7m4s.formula)). The routines for $[k]P$ on P-521 with [IFMA](../code/small/gen/rows521.go) and on [AArch64](../code/small/gen/a64times.go) run on this state.

The 2.5M + 4.5S form applies $2uv=(u+v)^2-u^2-v^2$ twice more. Used on $LN'$, with one halving, it brings the doubling to [3M + 4S](../formulas/catalogue/doubling/dbl-tangent-half-3m4s.formula). The second use is on $Z$. Since, between additions, $Z$ is read only by its own update, it can be updated once every two doublings, by the product $N_0N_1$ of two successive $N$. Because $2N_0N_1=(N_0+N_1)^2-N_0^2-N_1^2$ with both squares already at hand, as for two co-Z additions in [2010/309](https://eprint.iacr.org/2010/309), algorithm 9, half a multiplication per step turns into half a squaring. A pair of doublings then takes 5M + 9S, with 18 linear operations per doubling rather than 10 ([`dbl2-slope-5m9s`](../formulas/catalogue/doubling/dbl2-slope-5m9s.formula), [Lean](../proofs/NistP/Formulas/Doubling/Dbl2Slope5m9s.lean)).

That program uses a state that has no $X$ and holds $D/2$ where $X$ would be (`slope` in these file names, and the method SLOPE, do not refer to the slope plane). A step on this state needs 2M + 4S, plus the update of $Z$ ([`dbl-slope-3m4s`](../formulas/catalogue/doubling/dbl-slope-3m4s.formula)). Two routines for $[k]P$ on P-521 keep such a state: the routine with [AVX2](../code/small/gen/slope521.go) updates $Z$ every second doubling, and the routine in [general registers of x86-64](../code/small/gen/times521x.go) updates it at every doubling, for 3M + 4S. By operation count, 2.5M + 4.5S is suited to code in which squarings and sums are both cheap. [Measured](#comparison-and-measurements), at best it matches 4M + 3S to about 5%.

Dropping $Z$ ([`dbl-noz-3m3s`](../formulas/catalogue/doubling/dbl-noz-3m3s.formula)) lets the second form fit in three rounds of two multiplications ([Lean](../proofs/NistP/Formulas/Schedules.lean)), and two points can then be doubled together in four lanes. $P$ and $-2P$ come out over a shared denominator. From this pair, $3P$ and its tangent follow in 6M + 2S, again without the denominator ([`tpl-noz-6m2s`](../formulas/catalogue/doubling/tpl-noz-6m2s.formula); compare the co-Z tripling of Goundar, Joye and Miyaji, [2010/309](https://eprint.iacr.org/2010/309)). The five routines for $[k]P$ that use one table of odd multiples start that table with this tripling, up to signs and scale (for example the routine in [SVE2](../code/small/gen/svetable.go)).

## Doubling in vector lanes

In two lanes the 2M + 6S form of tangent coordinates doubles in four rounds, three of them squarings alone. In four lanes the tangent forms given here take three rounds, or two and a half with more multiplications; without division, the lower bound is two on average.

A vector register has two, four or eight lanes, and in one round it can carry out as many independent multiplications as it has lanes. The most expensive multiplication in a round fixes how long the round lasts. An empty lane does not shorten it.

### Two lanes

When there are two lanes, a round of two squarings is cheap, but a squaring placed in the same round as a multiplication costs as much as a multiplication would. In the eight-multiplication form, two further multiplications can be turned into squarings by means of $2LD=(L+D)^2-L^2-D^2$ and $2LN'=(L+N')^2-L^2-N'^2$, where the squares being subtracted are already computed. The resulting formula, [`dbl-pairs-2m6s`](../formulas/catalogue/doubling/dbl-pairs-2m6s.formula) ([Lean](../proofs/NistP/Formulas/Doubling/DblPairs2m6s.lean)), costs 2M + 6S over four rounds, and three of those rounds hold squarings alone:

```
round 1    g = N²       T = t²            μ = T + i − g
round 2    Z' = 2Z·N    v = g·X
round 3    G = g²       B = μ²            D = B − 12v
round 4    E = D²       c = (D + μ)²      N' = c + 8G − B − E
X' = D + 4v             t' = μ + N'       i' = 2E − B
```

The state holds $t,i$ with $\mu=2L=t^2-N^2+i$, which lets the product in $L'=E+\mu N'$ be taken from the square $t'^2$ of the next step. At the start, $t=0$ and $i=2L+N^2$. No halving is needed because the scale is doubled, and the output is $-2P$. A doubling that leaves $i'$ at double width has six reductions.

The four rounds cost M + 3S. The 2.5M + 4.5S form fills three and a half rounds ([counts](programs/out/doubling_counts.txt)), two of them with a multiplication, for 2M + 1.5S; by count the two are level at $S/M=2/3$, and the linear operations are 15 against 18.

Modified Jacobian coordinates can likewise be [paired into four rounds](../formulas/catalogue/doubling/dbl-modified-third-4m4s.formula), two of squarings and two of multiplications, and the 2M + 6S form matches their speed or is [slightly slower](#comparison-and-measurements). The 2M + 6S form has the merit of not using $a$: after each addition there is no $aZ^4$ to recompute. Before the first addition, that cost does not arise, so up to that point the modified form is an option, for example in the doublings that begin the tables of [paired windows](04-variable-base.md#paired-windows), a layout that sums the points of two neighbouring digits off the chain.

### Four lanes

For four lanes, the longest chain of dependent multiplications sets the cost, as long as the multiplications fit into the rounds. All the forms given so far need three rounds for a doubling ([counts](programs/out/doubling_counts.txt)). The new $N$ depends on the product $LD$, or on the product that replaces it, $D$ depends on $v=gX$, and $g$ is $N^2$, so three multiplications follow one another on the cycle $N\to g\to v\to LD\to N'$. Three rounds give 12 places. The eight-multiplication form fills 8 of them and the seven-multiplication form fills 7. One schedule for the eight-multiplication form, with $K$ and $E$ denoting the $L$ and $D^2$ of the previous step, is the following:

```
round 1    g = N²      m = K·N     z = N·Z       L = E + m
round 2    v = g·X     A = L²      G = g²        D = A − 3v   X' = A − 2v
round 3    c = L·D     E' = D²                   N' = 2c + G  K' = L   Z' = −z
```

The places left empty can take additional multiplications that make the chain shorter. $N'=2LA+g(g-6LX)$ can be computed [without waiting for $D$](../formulas/catalogue/doubling/dbl-early-ordinate-6m3s.formula), and Al Musa's update $L'=D(D+2A)+Lg^2$ [without waiting for $N'$](../formulas/catalogue/doubling/dbl-early-tangent-5m3s.formula). Used in alternation, the two forms complete two doublings in five rounds where six were needed before, and the count of multiplications rises from 14 to 17 ([`dbl2-alternating-11m6s`](../formulas/catalogue/doubling/dbl2-alternating-11m6s.formula); Lean proofs of [the result](../proofs/NistP/Formulas/Doubling/Dbl2Alternating11m6s.lean) and of [the rounds](../proofs/NistP/Formulas/Schedules.lean)).

Because this five-round double doubling has a point at every step, additions can go between the doublings. In four lanes it suits short chains, the doublings and additions that end a [run-time comb](04-variable-base.md#run-time-comb). In ROUNDS, one of the [other methods](#routines-and-other-methods), the two forms alternate in this way, and a window of four doublings and an addition takes thirteen rounds ([chapter 3](03-addition.md#windows-in-rounds-of-four)).

Whether five rounds are faster than six depends on the multiplier. We compare the fastest of four variants of the five-round form with the best of the other forms that have a point at every step, in test kernels on Ice Lake, Granite Rapids and Zen 4 ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `family`). The [AVX-512F](01-problem.md#multipliers-and-backends) kernels multiply in floating point and so are suitable only for public data. In these kernels the other form takes 7 to 13% longer per doubling on both curves. On P-384 with AVX2, the two forms agree to about 5% on Granite Rapids and Zen 4, and the five-round form takes 14% longer on Ice Lake. With IFMA-256 on P-384, the five-round form takes 14 to 22% longer.

### Lower bound on rounds

Division-free formulas that hold as identities on the curve use at least two rounds per doubling on average, however many lanes there are. A round can at most double the degree of everything computed before it, and a doubling multiplies the degree by four. Starting from a state of polynomials in $x$ and $y$ rather than from $x$ and $y$ alone saves at most a constant number of rounds ([Lean](../proofs/NistP/Formulas/LowerBound/Levels.lean)). For a program from $x$ and $y$ with Jacobian output that is correct only at the rational points of our curves, the bound is proved for chains of up to 190 doublings on P-384 and 258 on P-521, and it fails for chains longer than half a scalar. [Appendix D](D-bounds.md#two-rounds) sets out the model and the proofs.

## The slope plane

Four lanes are enough to attain the bound of two rounds. A doubling in the slope plane consists of [two full rounds of four multiplications](#the-doubling-formula) plus three subtractions. It is by a wide margin [the fastest form](#comparison-and-measurements) in the test kernels that fill their registers best with four multiplications at a time: those for IFMA-256 on P-384 and, in floating point, those for AVX2 on P-384 and AVX-512F on both curves. The state is not a point: code must [enter and leave the plane](#entry-exit-and-overhead), and additions happen outside it. With this step of eight multiplications, the exit [uses $a$](#recovering-the-scale), which must be nonzero; it is given here for $a={-3}$.

### Coordinates of weight one

In tangent coordinates, $X,N,L$ scale as $Z^2,Z^3,Z^4$, and their weights 2, 3, 4 are unequal. A doubling quadruples every weight, which brings $L'$ to weight 16. Its term $N^4X^2$ is a product of six factors, but no product from two rounds of multiplications has more than four. Were all coordinates of one weight, four factors would be enough for four times that weight. Moving to an isomorphic curve by $x\mapsto u^2x$, $y\mapsto u^3y$ multiplies a slope by $u$, a difference of $x$-coordinates by $u^2$ and a $y$-coordinate by $u^3$, so a difference of $x$-coordinates divided by a slope has weight one, as a slope does.

The tangent at $P$ meets the curve at $-2P$; the tangent at $-2P$ meets it at $4P$. Denote the $x$-coordinates of these three points by $x_0,x_1,x_2$ and, as in Figure 2.1, the sum of the tangent slopes at $P$ and $2P$ by $\sigma$, and define

```math
t=\frac{x_0-x_1}{\sigma},\qquad e=\frac{x_1-x_2}{\sigma},\qquad w=e+t .
```

The denominator is $\sigma$ and not another slope, because the tangent identity $\sigma\cdot2y(2P)=(x_0-x_1)^2$ makes the $y$-coordinate a monomial in the state too: $2y(2P)=\sigma t^2$.

<img src="../figures/02-register.png" width="540" alt="A real curve with P, minus 2P and 4P joined by two segments, the tangents at P and at minus 2P. Guides drop their x-coordinates onto bars e of 2 units, t of 3 and w of 5. The vertical gap between the two tangent lines one unit before minus 2P is sigma, 18 units. Both axes are divided by sigma, and the vertical scale is one tenth of the horizontal. Wires lead from e, sigma, t and w into four cells, the lanes: e, sigma, w, t.">

*Figure 2.2. The state (σ, t, e) = (18, 3, 2) of a point P; the register contains e, σ, w and t up to a common factor, so no division takes place.*

Under passage to an isomorphic curve, $\sigma,t,e$ all acquire the same factor $u$. This makes the triple $(\sigma:t:e)$ a point of a projective plane, which we call the slope plane. If $P$ has order greater than four, this point determines the curve and $\pm P$ up to isomorphism ([Lean](../proofs/NistP/Formulas/Overview.lean), `plane_eq_iff`). A doubling needs neither $a$ nor $b$: the state determines its curve.

This plane, seen as a parametrization of curves with a marked point, dates back to [Greenhill](https://zenodo.org/records/1924909) (1894) and [Levi](https://archive.org/details/attidellarealeac43real) (1908). In other coordinates, [Halphen](https://archive.org/details/traitedesfonctio01halprich) (1886) writes multiplication by an arbitrary integer as a substitution.

### Derivation

The state describes three consecutive points of the sequence $P,-2P,4P,\dots$ by the differences $x_0-x_1=\sigma t$ and $x_1-x_2=\sigma e$. A doubling advances the sequence by one point: the second difference of one state, $\sigma e$, is the first difference of the next.

<img src="../figures/02-window.png" width="540" alt="Four rows on one curve showing slope-plane states along consecutive doublings: the states of P, minus 2P, 4P and minus 8P, in exact values, up to sign. In each row, two tangent segments join three consecutive points of the sequence; their slopes differ by sigma. Bars give the differences sigma t, sigma w and sigma e. The bar sigma e at the end of a row is the bar sigma t at the start of the next. At right, the four signed lanes of each state.">

*Figure 2.3. Four consecutive states, exact up to sign; each bar is σ times its lane, and the σe of one row is the σt of the next.*

We work with exact values, without a common factor. Let $y_1,y_2$ be the $y$-coordinates of $2P$ and $4P$, and $\lambda_0,\lambda_1$ the tangent slopes at $P$ and $2P$. The relations $x_1=\lambda_0^2-2x_0$ and $x_2=\lambda_1^2-2x_1$ imply $e=\lambda_0-\lambda_1-2t$, from which follow $2\lambda_0=\sigma+e+2t$ and $2\lambda_1=\sigma-e-2t$. The tangent identity gives $2y_1=(\sigma t)^2/\sigma=\sigma t^2$. Following the tangent at $2P$ across the difference $\sigma e$ leads to $2y_2=2\lambda_1\sigma e-2y_1=\sigma(\sigma e-w^2)=\sigma F$, with $F=\sigma e-w^2$ ([Lean](../proofs/NistP/Formulas/Overview.lean), `plane_of_slopes`).

The next state is that of the points $2P,{-4}P,8P$, and we give its exact values the index 1. A second use of the tangent identity makes the new sum of slopes $\sigma_1=(\sigma e)^2/(\sigma F)=\sigma e^2/F$, and the new $t$ is $t_1=F/e$, the difference $\sigma e$ divided by that sum. For the new state the relation $2\lambda_0=\sigma+e+2t$ becomes $\sigma_1+e_1+2t_1=2\lambda_1$, and after substituting $t_1=F/e$ one finds $\sigma_1+w_1=t^2/e$. The state is projective, so multiplying by $eF$ clears the denominators: $\sigma'=\sigma e^3$, $t'=F^2$ and $\sigma'+w'=t^2F$.

Exact values further satisfy $2y_0=\sigma t(\sigma+w)$, and $3P$ is described by the same quantities: $x_1-x(3P)=tw$, $2y(3P)=te(\sigma+w)$ ([`plane-multiples-5m1s`](../formulas/catalogue/doubling/plane-multiples-5m1s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneMultiples5m1s.lean)). The tables of [chapter 4](04-variable-base.md#run-time-comb) come from these formulas.

### The doubling formula

It follows that doubling induces a map of the slope plane to itself ([`plane-dbl-w-4m4s`](../formulas/catalogue/doubling/plane-dbl-w-4m4s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneDblW4m4s.lean); with $e$ kept in place of $w$, [`plane-dbl-4m4s`](../formulas/catalogue/doubling/plane-dbl-4m4s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneDbl4m4s.lean)):

```
round 1    e₂ = e²      G = σ·e     u = w²      t₂ = t²       F = G − u
round 2    σ' = e₂·G    η' = η·F    t' = F²     H = t₂·F      w' = H − σ'   e' = w' − t'
```

This doubling is two rounds of four multiplications plus three subtractions, and involves no constants. Seven of the multiplications advance the triple. The eighth, in the spare lane of round 2, updates a value $\eta$ tracking the common factor (see [below](#recovering-the-scale)). Laid out in lanes, the step is shaped like an Edwards doubling, but with fewer sums. Round 1 is $(e,\sigma,w,t)\cdot(e,e,w,t)$ and round 2 is $(e_2,F,F,t_2)\cdot(G,\eta,F,F)$, lane by lane. The loop is cut after round 2, and the next step accordingly begins by forming $w$ and $e$.

<img src="../figures/02-kernel.png" width="540" alt="Two doublings drawn as four-lane kernels, read from top to bottom. Left, Edwards as in curve25519-dalek: from X, Y, Z, T one addition gives X+Y; round 1 squares X, Y, Z and X+Y into S1 to S4; four more additions or subtractions, one with a doubled input, give S5, S6, S8, S9; eight wires carry these to round 2, whose multiplications S8 S9, S5 S6, S6 S8, S5 S9 are the new X, Y, Z, T. Right, the slope plane as in the backend ifma: from sigma, eta, t, H two subtractions give w = H minus sigma and e = w minus t; round 1 makes e squared, sigma e, w squared, t squared, named e2, G, u, t2; one subtraction gives F = G minus u; round 2 makes e2 G, eta F, F squared, F t2, which are the new sigma, eta, t and H. A dashed wire carries eta past round 1.">

*Figure 2.4. Two doublings as four-lane kernels: the Edwards doubling (a = −1, names as in curve25519-dalek 4.1), with five additions or subtractions, and the doubling in the slope plane, with three subtractions.*

Apart from the point at infinity, only points of order 2, 3 or 4 make entry into the plane fail, and only orders 6 and 8 make the step fail. No point on our curves has any of these orders. For a point of prime order greater than 3, no chain fails ([Lean](../proofs/NistP/Formulas/DoublingRuns.lean), `Plane.run_of_prime`).

The only way for the step to fail is a zero factor $eF$. The coordinates are, up to the common factor, values of division polynomials at $P$ ([Lean](../proofs/NistP/Formulas/PlaneDivision.lean)), and the exceptions can be read off from them. Taking $\psi_2=2y$,

```math
\sigma=\psi_3^3,\quad t=(\psi_4/\psi_2)^2,\quad w=\psi_5,\quad e=\frac{\psi_6}{\psi_2\psi_3},\quad F=\frac{\psi_8}{\psi_4},\quad \sigma+w=\psi_2^3\psi_4 .
```

Each of the three subtractions is a classical recurrence (Halphen's $\gamma_5,\gamma_6,\gamma_8$): the subtraction for $F$ is the recurrence for $\psi_8$, and those for $w'$ and $e'$ are the recurrences for $\psi_5$ and $\psi_6$ at $2P$. Each step, up to scale, takes the sequence $`\psi_n`$ to $`\psi_{2n}/\psi_2`$: $`\sigma'=(\psi_6/\psi_2)^3`$, $`t'=(\psi_8/\psi_4)^2`$, $`w'=\psi_{10}/\psi_2`$ (`plane_each_step`, [Lean](../proofs/NistP/Formulas/DoublingRuns.lean)).

Elliptic nets, too, compute with division polynomials (Shipsey, cited in Lauter and Stange 2008; Stange, [2006/392](https://eprint.iacr.org/2006/392)). A step there moves a window of eight terms of a sequence forward and can also add $P$. In [2015/284](https://eprint.iacr.org/2015/284) that step takes 28 multiplications.

<details><summary>Geometric interpretation of the two rounds</summary>

<img src="../figures/02-program.png" width="540" alt="A grid of four lanes: e, sigma, w, t, showing one doubling in the slope plane by lane and round. Columns are lanes and rows are registers; both axes are divided by the sigma of P, and bars below the line are negative. Every cell in the state and round 1 rows shows the same curve and tangent path P, minus 2P, 4P with one part coloured. Round 1 makes e squared, sigma e, w squared, t squared; F is sigma e minus w squared. Round 2 makes four rectangles: sigma prime = sigma e times e squared, eta prime = eta times F, t prime = F times F, H = t squared times F. Two subtractions lead to the last row, the state one point on, drawn on minus 2P, 4P, minus 8P; e prime and w prime are negative.">

*Figure 2.4a. Doubling (σ, t, e) = (18, 3, 2): up to the new factor, the result is e′, σ′, w′, t′ = −166, 144, −45, 121.*

<img src="../figures/02-round1.png" width="540" alt="A parabola touches the curve at P and passes through 2P and minus 4P. Measured vertically from its tangent at P, it lies t squared above at 2P and w squared at minus 4P; measured from its own tangent at 2P, e squared at minus 4P. The curve's tangents at P and minus 2P are sigma e apart there, and F is sigma e minus w squared. Horizontal lines carry the four vertical distances into four lanes for round 1 of the slope-plane doubling.">

*Figure 2.4b. The parabola tangent to the curve at P and passing through 2P also passes through −4P; in units of σ it is the squaring map, and its tangent at 2P is shown in green.*

<img src="../figures/02-round2.png" width="540" alt="A curve with the path P, minus 2P, 4P, minus 8P, illustrating round 2 of the slope-plane doubling with the four multiplications drawn as areas. The chord F from 4P to minus 4P is the common side of the rectangles F times F, eta times F and H, which is t squared by F. The lane at the left is e squared wide and sigma e high. A horizontal from where the tangent at 4P crosses the chord from 2P to minus 2P cuts H into sigma prime below and w prime above. Both axes are divided by sigma, and sigma, t, e are 50, 7, 2.">

*Figure 2.4c. In units of σ, the tangent at 4P meets the chord from −2P to 2P at height σ′/F above −2P; a horizontal line there divides H = t²·F into σ′ and w′.*

</details>

### Recovering the scale

When a chain of doublings ends we need a point on the original curve, and to get it we need the scale of the stored $\sigma,t,e$: the common factor $\kappa$ by which they are multiplied. It must be kept. When $ab\ne0$, as on our curves, the state gives $a\kappa^4$ and $b\kappa^6$ and so fixes $\kappa$ except for its sign, and that sign is what tells $P$ from $-P$. The update $\kappa'=\kappa eF$ would call for two multiplications, and round 2 has one lane to spare.

Keeping $\kappa^3$ current is possible with one multiplication. The cubes of the $e$ are already collected in $\sigma$, given that $\sigma'=\sigma e^3$, and the factors $F$ are all that is missing. Updating $\eta$ by $\eta'=\eta F$ keeps the relation $\kappa^3=\eta^3\sigma$ true: each side gets multiplied by $e^3F^3$.

The fourth power is taken from the curve. At the exit the state contains $P$ as $(x\kappa^2,y\kappa^3)$ and its tangent slope as $\lambda\kappa$, on the curve whose coefficient is $a\kappa^4$. Through $2\lambda y=3x^2+a$ these values determine $\kappa^4$ (for $a\ne0$), just as $aZ^4$ is obtained from the state at the end of Hamburg's ladder. Once $\kappa^3$ and $\kappa^4$ are known, no root needs to be taken. Multiplying the two coordinates by $(\kappa^3)^2$ and $(\kappa^3)^3$ turns them into $(x\kappa^8,y\kappa^{12})$: Jacobian coordinates with $Z=\kappa^4$.

### Entry, exit and overhead

Additions take place outside the slope plane, and moving into the plane and moving out of it come to approximately a dozen multiplications each. Accordingly, [chapter 4](04-variable-base.md#run-time-comb) puts the plane to work on one long chain of doublings and does the additions outside it, in parallel lanes and in a short chain at the end. That chapter also [weighs](04-variable-base.md#alternatives) the complete multiplication against Hamburg's ladder. Within the loop there is little overhead. In the shared assembly, a doubling with IFMA on P-384 has 450 vector operations, and the moves and subtractions between the rounds are 48 of them, around a ninth ([counts](../bench/results/tuning/kernels.csv), [chapter 10](10-field-vector.md#one-round-across-lanes)).

The entry from tangent coordinates is done in 6M + 5S ([`plane-entry-6m5s`](../formulas/catalogue/doubling/plane-entry-6m5s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneEntry6m5s.lean)), where $\kappa=\eta D$ and $D$ has the sign opposite to that of the $D$ of [tangent coordinates](#tangent-coordinates):

```
g = N²      D = 3g·X − L²     m = L·D      n = 2m − g²
t = n²      σ = D²·D          e = 2m·n − σ − 2t       η = N·Z·n
```

The exit to $P$, when $a={-3}$, costs 9M + 4S ([`plane-exit-point-9m4s`](../formulas/catalogue/doubling/plane-exit-point-9m4s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneExitPoint9m4s.lean)). The pair $(x,y)$ computed below is the point at scale $6\kappa$, with $c=(6\kappa)^3$ and $Z=(6\kappa)^4$:

```
l = σ + e + 2t     q = 12t·(σ + e + t)     x = 3(l² + 4σ·t)     y = 9q·σ
c = 216η²·η·σ      Z = x² − 2l·y           X = x·c²             Y = y·c²·c
```

Over the denominator $c$ the point is $(xZ,yc^2)$, and letting $x$ and $y$ share $\sigma t$ lowers the exit to 7M + 4S ([`plane-exit-point-7m4s`](../formulas/catalogue/doubling/plane-exit-point-7m4s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneExitPoint7m4s.lean)). The `plane-*` files of the [formula catalogue](../formulas/catalogue/doubling/README.md) contain the other entries and exits.

### Variants of the step

Computing $(t_2-F)F$ rather than $F^2$ limits every operand of round 1 to a sum of at most two products. The resulting doubling costs 5M + 3S ([`plane-dbl-two-terms-5m3s`](../formulas/catalogue/doubling/plane-dbl-two-terms-5m3s.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneDblTwoTerms5m3s.lean)). The lost squaring costs nothing in a round whose other lanes multiply. The C and Rust implementations double in this form on P-384 [in 512-bit registers](../code/small/gen/chain384.go) when they run on Zen 5.

Another idea, not used by the implementations, is to build rounds entirely out of squarings. For the step above, from the state $(\sigma,t,e,\eta)$, round 1 of two rounds of four multiplications cannot consist of four squarings ([Lean](../proofs/NistP/Formulas/LowerBound/FourSquares.lean), [appendix D](D-bounds.md#bounds-for-the-slope-plane-formula)). Two doublings without the scale, however, fit into five rounds of four squarings, with halvings ([`plane-dbl2-20s`](../formulas/catalogue/doubling/plane-dbl2-20s.formula); Lean for [the result](../proofs/NistP/Formulas/Doubling/PlaneDbl220s.lean) and [the rounds](../proofs/NistP/Formulas/Schedules.lean)). When the scale is included, the last round has three multiplications and one squaring ([`plane-dbl2-3m17s`](../formulas/catalogue/doubling/plane-dbl2-3m17s.formula)). If a round of squarings costs 0.6 of a round of multiplications, the operation count is $4\cdot0.6+1=3.4$ rounds rather than 4, but the linear operations grow in number from 6 to 26 ([counts](arguments/alternatives-points/out/catalogue.txt)).

<details><summary>Torsion and singular loci in the slope plane</summary>

At the scale of the division polynomials, three further identities are satisfied: $\sigma e-tw=\psi_7$, $\eta=\psi_4$ and $\kappa=\psi_3\psi_4$ ([Lean](../proofs/NistP/Formulas/PlaneDivision.lean)).

<img src="../figures/02-map.png" width="540" alt="Five rows of round maps, one column a lane: e, sigma, w, t. Each map is a disc showing the slope plane, the plane of all curves with a point ±P; lines mark the zero set of the lane, gray where it is positive. Multiplications overlay the zero sets of their operands. The three subtractions make a new conic, cubic and quartic, marked 8, 10 and 12, the order of P there. The last row is the state of 2P.">

*Figure 2.4d. Zero sets of the lanes in the slope plane, shown as a disc with rim σ = 0 and opposite points identified; a lane vanishes only where P has small order or the curve is singular.*

The points of each order from 1 to 4 are contracted to one point of the plane; the points of orders 5 and 6 form lines, and those of orders 7 and 8 form conics ([check](programs/plane_facts.py)). No failure arises from a value that vanishes at order 5 or 7. The point at infinity is the fixed point $(\sigma:t:e)=(27:4:1)$, where $\kappa=0$; it is the cusp of the cubic $C$ in the discriminant, which for exact values is $4a^3+27b^2=\sigma^3t^4(\sigma+w)^2C/16$ ([`plane-discriminant`](../formulas/catalogue/doubling/plane-discriminant.formula), [Lean](../proofs/NistP/Formulas/Doubling/PlaneDiscriminant.lean)). Since the [exits](#entry-exit-and-overhead) that recover the scale from $\eta$ send infinity to $(0,0,0)$, a chain of doublings must never pass through it. Plane maps of degree four that double, up to sign, on a pencil of cubics are classical ([Halphen](https://zenodo.org/records/2087277) 1879; Desboves 1886, cited in [Bonifant, Dabija and Milnor](https://arxiv.org/abs/math/0601015), 2007).

</details>

## Comparison with Edwards doubling

The two doublings of Figure 2.4 have the same structure, but only for Edwards curves do we have an addition law. Round 2 of the Edwards doubling multiplies four values arranged in a cycle, each by its two neighbours. The Edwards addition ends with the same four multiplications. In the slope plane, the factor $F$ is shared by three of the four multiplications of round 2. A triple $(\sigma:t:e)$ fixes its point only up to sign and at its own scale, so two triples do not tell $P+Q$ from $P-Q$, and an addition has to bring in their relative scale. We know no short formula for it, and the question is [open](15-worth.md#open-questions).

<img src="../figures/02-edwards.png" width="540" alt="Two two-round doublings side by side. Left, an Edwards curve with P and P − T4; bars Y, X, their sum, and Z are the inputs; four lanes hold the squarings of X+Y, Z, Y and X in round 1; then in round 2 a ring of four corners whose four edges are the multiplications X', Z', Y', T'. Addition ends in the same round 2. Right, a Weierstrass curve with P, −2P and 4P joined by tangents; bars e, t and their sum w are the inputs; lanes hold e squared, sigma e, w squared, t squared; then in round 2 a star at F with edges to t squared, to itself and to eta, and one separate edge from e squared to sigma e. For addition in the slope plane no formula is known.">

*Figure 2.5. The doubling of Hisil, Wong, Carter and Dawson for a = 1 (for a = −1, X² + Y² and Y² − X² swap places, including in the top right corner), and the doubling in the slope plane.*

The two rounds also arise differently. Round 1 on the Edwards curve gives two points the same values precisely when they coincide or differ by the point $T_2=(0,-1)$ of order two. That makes round 1 a 2-isogeny and round 2 its dual. A curve without a rational point of order two has no rational 2-isogeny, and a hand-worked argument shows that doubling also fails to factor on pairs $(E,{\pm P})$ of a curve and a point up to sign ([checks](programs/plane_facts.py)).

For a point whose $x$-coordinate is an indeterminate, the $x$-coordinates of its four halves are the roots of an irreducible quartic, whose resolvent cubic stems from the points of order two. Its Galois group is [$S_4$](arguments/plane-geometry/geometry.py) for a varying curve and $A_4$ for P-384 or P-521 taken singly. Both groups are primitive, which leaves degree one or four as the only options for a first step through which doubling factors. Round 1 in the slope plane is generically one-to-one, and round 2 generically four-to-one. If $e\ne0$, the outputs of round 1 give back the state as $(\sigma:t:e)=(G:(u-t_2-e_2)/2:e_2)$.

There is little room for a better plane. A [pen-and-paper argument](arguments/plane-forced/README.md), in which a program checks one finite list, shows that in any birational plane model of the pairs $(E,{\pm P})$ up to isomorphism the degree of doubling is at least four. It also shows that, up to linear changes of coordinates, only this plane and an $x$-only model attain four. [Appendix D](D-bounds.md#plane-models) gives the conditions, and those of a related bound of seven multiplications at two rounds. The map of the slope plane itself, from free coordinates at a constant scale, cannot be computed without division in fewer than seven multiplications, no matter how many rounds are allowed, or in fewer than eight when $\eta$ is included ([Lean](../proofs/NistP/Formulas/LowerBound/PlaneProducts.lean)).

## Comparison and measurements

Which doubling to choose depends mostly on how many multiplications the code computes at a time. For one, the choice is tangent coordinates with eight or seven multiplications. For two, it is the slope plane, or the 2M + 6S form for code that places additions between the doublings. For four, it is the slope plane. The operation counts are in [the table above](#forms-and-costs).

Figure 2.6 reports the time of five [kinds of doubling](#method) in test kernels for each [multiplier and register width](01-problem.md#multipliers-and-backends). The five kinds, each a group of related forms, are standard, tangent, tangent in seven multiplications, 2M + 6S and slope plane. The rows are grouped by the number of multiplications that the fastest kernel on Ice Lake computes simultaneously. Ranges cover Ice Lake, Granite Rapids and Zen 4, with Zen 5 named where it is added. Two times that differ by roughly 5% or less are treated as equal ([chapter 12](12-search-measure.md#comparing-forms)). Every timing in the figure repeats a single doubling in a loop and leaves out entry, exit and table.

<img src="../figures/02-winners.png" width="540" alt="A table of multipliers and register widths against five doubling formulas. Each cell is the extra time in per cent over the fastest formula on the same core, as a range over Ice Lake, Granite Rapids, Zen 4. One multiplication at a time. P-384 scalar: standard 9 to 12, tangent 0, tangent seven 0 to 9; P-384 IFMA-512: standard 8 to 12, tangent 0 to 9, tangent seven 5 to 12, 2M + 6S 13 to 22, slope plane 0 to 10; P-521 scalar: standard 7 to 8, tangent 2 to 7, tangent seven 0; P-521 AVX2: standard 13 to 17, tangent 13 to 17, tangent seven 0, 2M + 6S 4 to 6, slope plane 18 to 27; P-521 IFMA-256: standard 6 to 8, tangent 6 to 11, tangent seven 0 to 1, 2M + 6S 1 to 6, slope plane 0 to 4. Two at a time. P-384 IFMA-128: standard 0 to 5, tangent 9 to 10, tangent seven 7 to 13, 2M + 6S 2 to 7, slope plane 0; P-521 IFMA-128: standard 0 to 3, tangent 11 to 17, tangent seven 5, 2M + 6S 0 to 7, slope plane 0 to 4; P-521 IFMA-512: standard 4 to 5, tangent 5 to 10, tangent seven 5 to 8, 2M + 6S 4 to 7, slope plane 0. Four at a time. P-384 AVX2: standard 44 to 57, tangent 38 to 48, tangent seven 54 to 74, 2M + 6S 39 to 50, slope plane 0; P-384 IFMA-256: standard 17 to 20, tangent 15 to 17, tangent seven 16 to 21, 2M + 6S 22 to 24, slope plane 0; P-384 AVX-512F: standard 43 to 47, tangent 28 to 33, tangent seven 51 to 54, 2M + 6S 52 to 61, slope plane 0; P-521 AVX-512F: standard 42 to 49, tangent 32 to 35, tangent seven 55 to 64, 2M + 6S 42 to 51, slope plane 0. Groups follow the fastest kernel on Ice Lake. Four at a time in the plane is fastest for P-384 IFMA-512 on Granite Rapids and Zen 4, and for P-521 IFMA-256 on Zen 4. On Zen 5 in IFMA-512 the plane is fastest: the others take at least 30% more time on P-384 and at least 11% more on P-521.">

*Figure 2.6. Extra time of each kind of doubling over the fastest kind on the same core, in per cent, in test kernels.*

Four multiplications at a time favour the slope plane by a wide margin. It needs two rounds, and every other form needs two and a half or three. The second-fastest form is 15 to 17% slower with IFMA-256 on P-384, and 28 to 48% slower in floating point, which is suitable for [public data only](01-problem.md#multipliers-and-backends).

With IFMA-256 on P-384, the second-fastest form is the one that stores the previous line, with one element spread across the lanes. On Ice Lake it takes 211 cycles, while the plane takes 183 ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `doubling`). The routine for $[k]P$ on P-384 with IFMA contains both. Its [long chain](../code/small/gen/split384.go) doubles in the slope plane, and the [short chain](../code/small/gen/rows384.go) after it, which holds the additions, doubles from the previous line. In the short chain a doubling takes 20 to 24% more cycles than in the plane on the three cores, and 12% more on Sapphire Rapids, the core for which the routine is chosen ([shapes.csv](../bench/ablations/results/ice-lake/shapes.csv), rows `steps`).

For two at a time the gaps are small. The time for the 2M + 6S form is 0.98 to 1.07 times that of the better of modified Jacobian coordinates and the slope plane. A chain without additions can stay in the plane, and in ifma128, the [backend](../code/small/MACHINE.md#backends) with two IFMA lanes, it does. The 2M + 6S form handles chains with additions, because the plane offers no addition and modified Jacobian coordinates need the coefficient $a$. The routine for $[k]P$ on P-384 in [SVE2](../code/small/gen/svetimes.go) uses this form, with six multiplications in three rounds of two lanes and $Z'$ and $g^2$ [beside them](../formulas/catalogue/doubling/dbl-pairs-beside-2m6s.formula) in general registers.

For one at a time, the outcome varies by curve. P-384 has expensive reductions and sums, and there eight multiplications in tangent coordinates are fastest, except with IFMA-512 on Zen 4, where they take 9% longer than the slope plane, which runs four at a time there. In scalar code the best of the standard and modified Jacobian doublings takes 9 to 12% longer. On P-521 the expensive part is multiplication, so the seven-multiplication forms are fastest, and the best of the standard and modified Jacobian doublings takes 7 to 8% longer.

Vector code that spreads one multiplication across its lanes follows this pattern. An assignment of this kind that fills the registers well is competitive with the slope plane. On P-521, seven multiplications match the plane in IFMA-256 and are considerably faster than it in AVX2.

The starting point for new P-521 code that multiplies one at a time should be 4M + 3S. The 2.5M + 4.5S form is not the fastest of its kind in these measurements. In scalar code it takes 3 to 4% longer than the fastest form. When it replaces the first seven-multiplication form, six doublings plus an addition become 4 to 9% slower ([summary.csv](../bench/ablations/results/summary.csv), rows `window`). In AVX2 it is as fast as the second seven-multiplication form on Granite Rapids, 15% slower on Ice Lake and Zen 5, and 16% slower on Zen 4 ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `family`). Even so, two routines work with its state without $X$. The routine in AVX2 is chosen on Zen 2 and Zen 3, and the test kernels were not timed on these cores. The x86-64 routine in general registers obtains its sums more cheaply than the scalar test kernels do, because it [computes them in vector registers](09-field-scalar.md#vector-assisted-multiplication-for-p-521).

### Method

Within each comparison of Figure 2.6 the kernels are written by one generator program and their [instruction schedules](12-search-measure.md#searching-for-instruction-schedules) come from searches of equal effort ([scalar](../bench/ablations/scalar/README.md), [vector](../bench/ablations/vector/README.md)). The one place register width enters is the assignment of field elements to lanes. For instance, one P-384 element in IFMA-512 spans eight lanes, which means the code computes one multiplication at a time. A cell of Figure 2.6 gives, for its kind, the best combination of form and lane assignment ([list of forms](../bench/ablations/vector/races.py)). The first three kinds consist of these forms:

- "standard": the standard and modified Jacobian doublings, and a [5M + 3S doubling](../formulas/catalogue/doubling/dbl-zz-5m3s.formula) for $a={-3}c^2$ that keeps $cZ^2$ and is the best of this kind for P-384 in IFMA-512;
- "tangent": the eight-multiplication forms, the form that stores the previous line and the five-round double doubling;
- "tangent, seven": the two 4M + 3S forms and the 2.5M + 4.5S form, plus, in vector code, 3M + 4S forms and a [3.5M + 3.5S form](../formulas/catalogue/doubling/dbl2-tangent-open-7m7s.formula), which updates $Z$ every second doubling.

<details><summary>Measurements by core</summary>

The scalar ratios below are for one doubling, as ranges over Ice Lake, Granite Rapids and Zen 4 and, on P-521, over multiplications called as functions or inlined ([summary.csv](../bench/ablations/results/summary.csv), rows `doubling` and `doubling-in-line`).

| time relative to tangent, eight multiplications | P-384 | P-521 |
|---|--:|--:|
| best of standard and modified Jacobian | 1.09–1.12 | 1.01–1.06 |
| first seven-multiplication form | 1.03–1.11 | 0.93–0.99 |
| second seven-multiplication form | 1.00–1.09 | 0.94–1.01 |

For vector code, the table below holds ratios of times in the kernels of Figure 2.6 and adds Zen 5 ([vector.csv](../bench/ablations/results/ice-lake/vector.csv)). A ratio above 1 means that the second form named is the faster one. The arithmetic of AVX2 on P-384 and of AVX-512F is double-precision floating point.

| | Ice Lake | Granite Rapids | Zen 4 | Zen 5 |
|---|--:|--:|--:|--:|
| **best other kind / slope plane** | | | | |
| P-384, IFMA-256 | 1.15 | 1.15 | 1.17 | 1.19 |
| P-384, AVX2 | 1.48 | 1.41 | 1.38 | 1.36 |
| P-384, AVX-512F | 1.33 | 1.28 | 1.32 | 1.35 |
| P-521, AVX-512F | 1.33 | 1.35 | 1.32 | 1.37 |
| P-384, IFMA-128 | 1.02 | 1.00 | 1.05 | 0.99 |
| P-521, IFMA-128 | 0.97 | 1.01 | 0.97 | 1.02 |
| P-521, IFMA-512 | 1.04 | 1.04 | 1.05 | 1.11 |
| P-384, IFMA-512 | 0.91 | 1.00 | 1.09 | 1.30 |
| P-521, IFMA-256 | 0.96 | 0.96 | 1.01 | 0.94 |
| P-521, AVX2 | 0.79 | 0.83 | 0.85 | 0.88 |
| **2M + 6S / modified Jacobian** | | | | |
| P-384, IFMA-128 | 1.05 | 1.02 | 1.00 | 1.06 |
| P-521, IFMA-128 | 1.07 | 0.99 | 0.98 | 1.02 |
| P-521, IFMA-512 | 1.02 | 1.00 | 1.01 | 1.10 |

Once there are eight independent points, one per lane, the multiplication count matters again. In IFMA-512, the best of the "standard" and "tangent" kinds takes 1.07 to 1.09 times as long as the fastest seven-multiplication form on P-521, and 0.92 to 1.03 times as long on P-384 ([ratios.txt](../bench/results/ratios.txt), rows `points`, all four cores). On P-521 that form is of the 4M + 3S kind on Ice Lake and Granite Rapids and is [`dbl-ahead-3m4s`](../formulas/catalogue/doubling/dbl-ahead-3m4s.formula), whose state holds the denominator one step ahead, on Zen 4 and Zen 5; the 2M + 6S form stays within about 3% of it ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `points`). Rewriting the seven-multiplication doubling so that squares are summed before they are carried, or so that nearly all terms are added, yields no gain on P-521: three such forms take 0.93 to 1.06 times as long as the second seven-multiplication form, differences no larger than the scatter of the searches, and [`dbl-positive-3m4s`](../formulas/catalogue/doubling/dbl-positive-3m4s.formula) takes 1.03 to 1.13 times as long (rows `open`). In an [experiment](../bench/ablations/eight/README.md) that runs eight ECDH calls as bytecode, with every sum as one instruction, windows whose doublings take eight multiplications are faster with IFMA, on both curves, than windows whose doublings take seven.

</details>

### Whole calls of the C implementation

For an ECDH by the shared method, the C implementation produces the bases of its [run-time comb](04-variable-base.md#one-sign-per-base) by a single chain of doublings, 320 of them for P-384 and 435 for P-521. An experiment replaces the doubling in this chain, together with its entry and exit, and times complete calls in which no routine takes over the multiplication ([method and limits](../bench/ablations/programs/README.md), [programs.csv](../bench/ablations/results/ice-lake/programs.csv), rows `bases`). Every form, including the slope plane, runs as a [bytecode](../code/small/MACHINE.md#bytecode-programs) loop. Entries give times relative to the slope plane, as ranges over Ice Lake, Granite Rapids and Zen 4, for the [backends](../code/small/README.md#backends) ifma (four multiplications at a time) and mulx (one).

| doubling | ifma, P-384 | ifma, P-521 | mulx, P-384 | mulx, P-521 |
|---|--:|--:|--:|--:|
| Jacobian, $a={-3}$, in 4M + 4S | 1.28–1.31 | 1.28–1.32 | 1.06–1.07 | 1.02–1.05 |
| tangent, eight multiplications | 1.25–1.27 | 1.26–1.27 | 1.04–1.05 | 1.01 |
| tangent, first seven-multiplication form | – | – | 1.02–1.04 | 0.98–0.99 |

The other doublings lengthen the call by 25 to 32% with ifma, while with mulx all forms are within 7% of the slope plane. The setting favours the slope plane in both backends. With ifma, each element remains in a single lane, whereas the kernels of Figure 2.6 are free to pick a different assignment. In bytecode for mulx, every multiplication is reduced and every sum is a distinct instruction, so the sums of products in tangent coordinates save no reduction. With ifma, the doublings also make up a larger part of a call here than in the implementation: in bytecode they are 70 to 73% of a call with the slope plane, and in the programs of the implementation, where a single handler runs them as an assembly loop, they are 51 to 57% ([ratios](../bench/results/ratios.txt)).

The tangent forms can also be compared between the additions of windows, where the plane cannot be used. The ten [other methods](#routines-and-other-methods) place them there and run them as bytecode on every backend, so all ten are slower than the default call on the cores that were timed. Five of them share one layout, which uses six-bit windows over one table. For these five, the times of ECDH with eight multiplications and of ECDH with either 4M + 3S form differ by no more than 3% on Emerald Rapids in the backends portable and mulx. Compared with the fastest of these three, ECDH with 2.5M + 4.5S takes 13 to 28% longer and ECDH with 2M + 6S takes 20 to 39% longer, since each of their additional sums is an instruction ([table](../code/small/C.md#other-methods-and-layouts), [methods.txt](../bench/results/methods.txt)).

### Counts and timings

Dropping one of the eight multiplications saves less than the count suggests. In scalar code on x86-64 the eight-multiplication doubling is at most 8% slower than the better 4M + 3S form, whereas the ratio 8/7 would imply 14% ([ratios.txt](../bench/results/ratios.txt)). On a pure count of operations, 2M + 6S outperforms 4M + 3S one at a time only if $S/M<2/3$, and outperforms 3M + 4S only if $S/M<1/2$.

A [solver](arguments/doubling-by-price/price.py) hints at why the saving is small. From a cost per kind of operation it returns the cheapest of the first seven-multiplication form and its neighbours, among them 4M + 4S and 2.5M + 4.5S; neither the second form nor the slope plane is a candidate. The choice turns on two costs besides the multiplications: the linear terms, and the preprocessing of operands that several multiplications share, such as Karatsuba sums. Costs are taken relative to an unreduced multiplication, and a reduction counts as 30%.

At $S/M=0.8$ and with preprocessing free, the solver settles on 2.5M + 4.5S for a linear term costing up to 6%, on 4M + 3S from 8 to 15%, and on 4M + 4S at 20 and 30%. When linear terms are cheap, preprocessing at 50% moves the choice from 2.5M + 4.5S to 4M + 3S at $S/M=0.8$, and to 4M + 4S at $S/M=0.6$ ([grid](arguments/doubling-by-price/out/price.txt)).

## Alternatives

Other ways to double, or to make the forms above cheaper, have the drawbacks below.

| approach | drawback | useful when |
|---|---|---|
| ladders, 8M + 3S per bit | with their tables counted, windows need 9.4 multiplications per bit on P-521 and 10.3 per bit on P-384 ([chapter 4](04-variable-base.md#alternatives)) | tables or code size are costly, or there are four lanes |
| $x$-only doubling in two rounds | [11 multiplications](../formulas/catalogue/doubling/dbl-xonly-two-levels-7m4s.formula) in six lanes, or [eight](../formulas/catalogue/doubling/dbl-constants-two-levels.formula) with two scaled constants in the state; the slope plane also yields $y$ | |
| complete doubling in two rounds, [projective](../formulas/catalogue/doubling/dbl-projective-two-levels-11m3s.formula) | 14 multiplications and 11 reductions in eight lanes | more than four lanes are available and code free of exceptional cases is wanted |
| [tripling](../formulas/catalogue/doubling/tpl-jac-7m7s.formula) | 14 multiplications for 1.58 bits, also available [on any curve in four rounds of four](../formulas/catalogue/lanes/tpl-frame-4r4.formula); [17 in the slope plane](../formulas/catalogue/doubling/plane-tpl-12m5s.formula) | the curve has a 3-isogeny |
| [ten squarings](../formulas/catalogue/doubling/dbl-all-squares-10s.formula) in three rounds (Longa, [2008/100](https://eprint.iacr.org/2008/100), table 6.4) | 13 sums and [seven](arguments/alternatives-points/out/catalogue.txt) small multiples, where the slope plane makes three sums | sums cost little and a round of squarings costs less than two thirds of a round of multiplications; one at a time, the 9.5 squarings of [appendix D](D-bounds.md#multiplications-and-squarings) are fewer |
| [1M + 8S](../formulas/catalogue/doubling/dbl-square-rounds-1m8s.formula): two rounds of four squarings followed by a multiplication (compare `dbl-2007-bl`, 1M + 8S and a multiplication by $a$, the count Longa and Miri also report) | a third round is needed, and the carries and lane permutations lie on the critical path | squarings are cheap and carries short |
| dropping $Z$ from the chain of $[k]P$, or computing it elsewhere | $X,N,L$ fix only $Z^2$ (for $ab\ne0$), while adding a table entry needs $Z^3$; moving the multiplication into spare lanes or onto the scalar unit adds operations | a separate multiplier sits idle |

## Implementation

The method shared by our [C and Rust implementations](../code/small/README.md) and [Go implementation](../go/README.md) doubles in the slope plane on both curves and all processors. The other forms run in the routines and other methods of the C and Rust implementations.

### C, Rust and Go implementations

In the shared method the slope plane is used to build tables, and all its inputs are public points. The accumulator is doubled inside a [double-and-add through a parabola](03-addition.md#addition-through-a-parabola), except in the portable backend of the C and Rust implementations for key generation, signing and ECDH on stored peer tables, where it is doubled [as two sums](03-addition.md#doubling-as-two-sums).

[formulas.c](../code/small/c/formulas.c), which the Rust implementation mirrors, enters from an affine point in four rounds, twelve multiplications that include the test that the point is on the curve. It steps by [`plane-dbl-w-4m4s`](../formulas/catalogue/doubling/plane-dbl-w-4m4s.formula). It exits by `plane-exit-point-7m4s`, with the constants 3 and 216 moved into additions and into the scale of $\eta$, and with the squaring of the denominator and its product with $y$ merged into the step that brings the points to a common denominator. The Go implementation exits by the same formula with three more multiplications, by the constants 3 and 216.

In the C and Rust implementations, one bytecode instruction, [TWICE](../code/small/MACHINE.md#bytecode-programs), repeats the step. With IFMA and AVX2 a doubling is two [rounds in four lanes](../code/small/gen/rounds.go), and the backend ifma128 performs the multiplications [in pairs](../code/small/gen/narrow.go). On Zen 5 the backend ifma works in 512-bit registers, on P-384 with the [5M + 3S form](#variants-of-the-step) and on P-521 [in pairs](../code/small/gen/chain521.go). With SVE2 and NEON the multiplications of a round are shared between vector and general registers.

For a model in field operations, `entry6_spec` ([Lean](../proofs/NistP/SmallBase/Math/Plan.lean)) proves the entry, and `states_spec` ([Lean](../proofs/NistP/SmallBase/Math/Six.lean)) proves that the points extracted are the multiples $2^iP$. For the model of the Go implementation, `prongs_spec` ([Lean](../proofs/NistP/GoSmall/Math/Comb.lean)) proves both. The link from the model to the C and Rust implementations ([Lean](../proofs/NistP/Small/README.md#state)) holds within our models of the processor and the source text ([assumptions](../SOUNDNESS.md)). For C, the link holds mostly with a *stand-in* for the assembly (a function that replaces the call in the theorem), or only in [listed cases](../SOUNDNESS.md#c-and-rust-as-text-or-ir), each of which fixes such things as compiler switches and processor features.

### Routines and other methods

On [some cores](../code/small/MACHINE.md#routines) the C and Rust implementations run $[k]P$ as one routine of the shared assembly, with a doubling chosen for its multiplier. For ECDH, the caller can ask for ten [other methods](../code/small/C.md#other-methods-and-layouts), which run the same forms as bytecode on both curves and every backend ([chains](../code/small/gen/chains/chains.txt)). For each form, the table gives the first [kind of code](01-problem.md#implementations), in the order of chapter 1, in which it runs, followed by its routines and methods. If a routine or method has a long chain in the slope plane, as a [run-time comb](04-variable-base.md#run-time-comb) does, that chain is followed by a short chain that carries the additions and uses a different doubling. The designs are listed in [Appendix A](A-lifting.md#design-of-the-routines).

| form | runs in | routines for $[k]P$ | other methods |
|---|---|---|---|
| slope plane | main calls | P-384: long chains with [IFMA](../code/small/gen/split384.go) and, for verification, [in floating point](../code/small/gen/open384.go) | the tables of all ten |
| tangent, eight multiplications | routine | P-384 in general registers: [x86-64](../code/small/gen/times384x.go), [from $-N^2$](../formulas/catalogue/doubling/dbl-tangent-negsq-4m4s.formula); [AArch64](../code/small/gen/times384.go), [with $LN'$ deferred](../formulas/catalogue/doubling/dbl-lagged-4m4s.formula) | EIGHT; SEVEN_FIRST, once in a window; ROUNDS, at the end |
| storing the previous line, 5M + 3S | routine | P-384: [short chain with IFMA](../code/small/gen/rows384.go) | [SPLIT](../formulas/catalogue/doubling/dbl-line-neg-5m3s.formula), [TRIPLED](../formulas/catalogue/doubling/dbl-line3-5m3s.formula) |
| first seven-multiplication form | other method | | SEVEN_FIRST |
| second seven-multiplication form | routine | P-521: [IFMA](../code/small/gen/rows521.go), [AArch64](../code/small/gen/a64times.go) | SEVEN, PAIRED |
| 3M + 4S without $X$ | routine | P-521 in general registers: [x86-64](../code/small/gen/times521x.go) | SLOPE, once in a window |
| 2.5M + 4.5S | routine | P-521: [AVX2](../code/small/gen/slope521.go) | SLOPE |
| 2M + 6S | routine | P-384: [SVE2](../code/small/gen/svetimes.go) | [SIX](../formulas/catalogue/doubling/dbl-six-2m6s.formula), [NINE](../formulas/catalogue/doubling/dbl-ahead-squares-2m6s.formula) |
| five-round double doubling | other method | | [ROUNDS](../formulas/catalogue/lanes/win16-add-13r4-sq6.formula) |
| standard | [experiment](#whole-calls-of-the-c-implementation) | | |
| modified Jacobian | [test kernel](#method) | | |

The two routines that double in the slope plane have no separate exit from it: $P$ and $3P$ are read directly from the states ($4P$ and $12P$ for the [tables of odd multiples up to 15](../code/small/gen/columns384.go) with IFMA are read from them too), and the $c$ and $Z$ of [the exit](#entry-exit-and-overhead) are folded into the common denominator of the tables ([chapter 4](04-variable-base.md#run-time-comb)). The short chain in floating point is scheduled [in rounds](03-addition.md#windows-in-rounds-of-four) together with its additions.

Like the method TRIPLED, the routines on P-384 in SVE2 and on P-521 on AArch64 hold $3X$ instead of $X$. Then $3v=g\cdot3X$ is itself a product, and $D=A-3v$ is a single subtraction. $[k]G$ needs [few doublings or none](05-fixed-base.md#summing-a-column). With IFMA in four lanes, its routine on P-521 [joins the lanes](../code/small/gen/join521.go) by nine doublings of the second seven-multiplication form, and its routine [on P-384](../code/small/gen/comb384.go) joins them by steps $4R+T$ that factor $L$ in the same way as the standard doubling.

Chapter 14 states what is proved about the [routines](14-assurance.md#routines) and about the [other methods](14-assurance.md#further-calls-and-other-methods).

The formulas and their exceptional cases are listed in the doubling part of the [formula catalogue](../formulas/catalogue/doubling/README.md), and for each there is [a theorem of the same name](../proofs/NistP/Formulas/Doubling/). A [short program](../bench/ablations/catalogue/README.md) turns each formula file into bytecode, tests it against the group law on every backend and times it.
