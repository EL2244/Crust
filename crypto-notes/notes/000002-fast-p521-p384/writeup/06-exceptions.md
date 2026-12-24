# 6. Exceptional cases

The fast addition formulas of chapters 3 to 5 are incomplete: they fail for equal operands or an operand at infinity, and most need distinct $x$-coordinates. Code that handles a secret scalar must not branch on these cases. We show that secret inputs never produce them, except in one final addition, which some layouts fix under a mask. A *layout* is how a scalar multiplication arranges its digits and tables, together with the order of its additions and their formulas.

The [complete formulas](../formulas/catalogue/standard/add-complete-rcb-12m.formula) of Renes, Costello and Batina ([2015/1060](https://eprint.iacr.org/2015/1060)) have no exceptional cases on a curve of odd order, which would make any argument about scalars unnecessary. Our code stays with the incomplete formulas for speed. In scalar code, using these complete formulas at every step multiplies the running time of $[k]P$ [by a factor of 1.7 to 1.8](#alternatives) compared with the best incomplete formulas.

When there is one base point $P$, of prime order $n$, every addition combines two multiples $[u]P$ and $[v]P$. It fails only if the integers $u$ and $v$ *collide*: one of them is zero, or they are equal or opposite, modulo $n$. A scalar for which some addition fails is an *exceptional scalar*. For a scalar recoded as $K$ in signed odd digits, the table below gives the cases, together with the two cases to which no argument about scalars applies.

| case | result |
|---|---|
| [operands on disjoint bit positions](#the-odd-digit-lemma) | no collision if their sizes sum to less than $n$; in a windowed chain this covers all additions but the last |
| [the last addition](#the-last-addition) | equal operands for at most one positive $K$ below $n$, which under a size condition is $n$ with a known set of bits inverted; [seven methods](#removing-the-exceptional-scalar) remove it |
| [steps that add the accumulator twice](#steps-that-add-the-accumulator-twice) | finer arguments; a comb that [starts from $2P$](#starting-from-2p) has no exceptional scalar under size conditions, and a comb joined through a parabola from its top column has none when there are [spare bit positions or a suitable offset](#final-combination-of-eight-lanes) |
| any other layout | the [layout checker](#the-layout-checker) rejects it or lists its exceptional scalars |
| [two base points](#two-base-points) | one complete addition, for secret scalars |
| [public inputs](#public-inputs) | one test of the denominator at the end; if it is zero, a complete method decides |

The methods carry over to other curves, though their outcomes depend on $n$. The lemma, the closed form for the exceptional scalar of the last addition and the checker's soundness are proved for every order $n$ satisfying their conditions. The argument for a comb starting from $2P$ is independent of the bits of $n$. All of them assume a point of order $n$ and a scalar in $[1,n-1]$. Any [changed layout](#changing-a-layout) must be checked again.

Each kind of layout in our [C, Rust and Go implementations](../code/small/README.md) has its own argument. The combs of their [shared method](01-problem.md#implementations) start at $2P$, start at the top column, or double by two sums. With one base point, none of them has an exceptional scalar in $[1,n-1]$. The C and Rust implementations also have [routines](../code/small/MACHINE.md#routines), whole multiplications in assembly. Each of them is covered either by a lemma or by the layout checker, which is proved sound. If the layout of a routine has an exceptional scalar, the routine replaces the scalar or selects the result.

Links named after theorems lead to their Lean proofs (see the [list of theorems](../proofs/THEOREMS.md)). The theorems concern integers, points and models of the code and use no axioms beyond Lean's standard ones. The [last section](#implementation) takes up how they relate to the code.

## Reduction to integers

An addition with equal, opposite or infinite operands will be called *exceptional*. If $P$ has order $n$, the sum $[u]P+[v]P$ is exceptional exactly when at least one of $u$, $v$, $u-v$, $u+v$ is divisible by $n$ ([addOkZ_iff](../proofs/NistP/Scalar/WindowGroup.lean)). The task reduces to finding which integers $u$ and $v$ can arise from a scalar. For odd windows, this is the argument of Bos, Costello, Longa and Naehrig ([2014/130](https://eprint.iacr.org/2014/130), section 4.1), and it also appears in circuits for proof systems ([2019/1021](https://eprint.iacr.org/2019/1021)).

The chord through two points has a slope whose denominator is the difference of their $x$-coordinates, and this difference vanishes when the points are equal or opposite. Equal points give a wrong result. Opposite points give the correct result, the point at infinity $O$, but the next step fails on it. Doublings pose no problem: the group order is a large prime, and on a finite point the doubling formulas never fail. The next table shows, for each formula, the inputs on which it fails. In it, $Z$ is the denominator of the result and $Z=0$ represents $O$.

| step | wrong when | returns $Z=0$, as it should, when |
|---|---|---|
| [addition](../formulas/catalogue/standard/add-jac-12m4s.formula) $A+B$ | $A=B$, $A=O$ or $B=O$ | $A={-B}$ |
| doubling in Jacobian or [tangent coordinates](02-doubling.md#tangent-coordinates) (Jacobian extended by the numerator of the tangent slope) | never: the order is odd (Lean: [Jacobian](../proofs/NistP/Protocol/Sticky.lean), [tangent](../proofs/NistP/Formulas/OverAny.lean)) | the input is $O$ |
| doubling in the [slope plane](02-doubling.md#the-slope-plane), whose coordinates are formed from tangent slopes and differences of $x$-coordinates | the order of the point divides 6 or 8, which a large prime order excludes for any finite point ([Lean](../proofs/NistP/Formulas/Exact/Doubling/PlaneDbl4m4s.lean)) | |
| $(R+T)+R$ by two chords ([Lean](../proofs/NistP/Formulas/Exact/Addition/DaddChords13m5s.lean)) | $T={\pm R}$, or either operand is $O$ | $T={-2}R$ ([Lean](../proofs/NistP/Formulas/Addition/DaddChords13m5s.lean)) |
| $2R+T$ by a parabola ([Lean](../proofs/NistP/Formulas/MultiAdd.lean)) | $T=R$, or either operand is $O$ | $T={-2}R$ ([Lean](../proofs/NistP/Formulas/OverAny.lean)) |
| [level](03-addition.md#levels-and-trees) of independent sums over a common denominator | one of its pairs has equal $x$ ([Lean](../proofs/NistP/Formulas/Levels/Round.lean)) | the level is the last sum and $A={-B}$ |

Every addition needs to be covered, because shared denominators propagate a failure. A tree of additions computes each of its levels over one denominator, equal to the product of all the differences of $x$-coordinates in that level. A zero in any one of these differences destroys every sum of the level and every sum above it ([tree_ne_zero_iff](../proofs/NistP/Formulas/Levels/Tree.lean)). The differences in unused vector lanes count too. Eight calls sharing an inversion are exposed in the same way: a zero from one caller corrupts the other seven ([batchInv_zero](../proofs/NistP/Field/Batch.lean)). The two [further calls](../code/small/C.md#further-calls) that take eight keys or signatures therefore fail as a whole if a single input is refused.

Throughout, the scalar $k$ is taken to be in $[1,n-1]$ and $P$ to have order $n$, which in this setting just says that $P$ is any point of the curve other than $O$. These two assumptions make tables of small multiples safe by size: $[i]P=\pm[j]P$ would force $n$ to divide a small non-zero number ([all_steps_ok](../proofs/NistP/Scalar/TablePlans.lean)).

Our implementations all establish these assumptions themselves.

- In the C and Rust implementations, points are public, and a branch rejects an invalid one (for stored tables, when they are built). A key or nonce out of range sets a flag, and the [bytecode program](../code/small/MACHINE.md) runs to the end, stores zeros and fails ([api_sound](../proofs/NistP/Small/Api.lean), in a model). In that case a routine receives the scalar 1 instead of the key or nonce.
- The Go implementation tests the range of a private key when the key is made and that of a nonce when it signs, and it tests a point before building the point's tables.

The scalar 1 used in this way is a *dummy value*: it is chosen under a mask, and the result computed from it is discarded at the end. Code that also may not branch on the validity of a point can, by the same means, substitute $G$ for an invalid point (in a model, [mulBase_eq, mulPoint_eq](../proofs/NistP/Protocol/Shell.lean); [chapter 13](13-constant-time.md#secrets-and-the-interface)).

## The odd-digit lemma

Under a recoding into signed odd digits, two operands that draw on disjoint bit positions of the scalar cannot collide if their sizes add up to less than $n$. The order and bracketing of the additions play no part.

Chapter 4's [recoding](04-variable-base.md#signed-odd-digits) replaces bits with signs. Take $K$ to be $k$ if $k$ is odd, and $n-k$ if not. Then $`K=\sum_{i<L}e_i2^i`$, where each of the $L$ *bit positions* carries a sign $e_i={\pm1}$ and every term is present. In a windowed chain the accumulator comes straight from a doubling, which makes it a non-zero even multiple of $P$, and the digit is odd. As integers, then, the two can be neither equal nor opposite. This extends to sums over any two disjoint sets of bit positions: whatever the signs, the lowest term of a sum fixes its power of two.

> **Lemma.** The sum over a non-empty set of bit positions equals $2^m$ times an odd number, $m$ being the lowest bit position in the set. Two sums $A$, $B$ whose lowest bit positions differ are therefore non-zero, and they are neither equal nor opposite. If $`{|A|}+{|B|}<n`$, the same holds modulo $n$.

Lean proves the lemma in two forms, one that bounds each size by the sum of the weights $2^i$ ([sval_modEq, addOkZ_sval_of_val](../proofs/NistP/Scalar/RecodeSigned.lean)) and one that, for disjoint sets, works with the sizes themselves ([addOkZ_sval_of_sizes](../proofs/NistP/Scalar/WindowCases.lean)).

Inside a chain, the size condition is satisfied up to the last addition. Once the chain has worked down to bit position $j$, the accumulator equals the partial sum divided by $2^j$. Because $n$ is odd, this division leaves unchanged which sums are zero, equal or opposite modulo $n$, and the weights $2^i$ in use need only add up to less than $2^jn$ ([nzMod_sval_of_lt](../proofs/NistP/Scalar/CombPlain.lean)). For windows of $w$ bits, the division bounds the operands of every addition except the last by roughly $n/2^w$ ([window_small](../proofs/NistP/Scalar/WindowOdd.lean)).

Chapters 4 and 5 use other partitions of the signs. A [comb](05-fixed-base.md#signed-combs) picks its table entry using a small number of evenly spaced bit positions, called its *teeth*; moving every tooth along by one position yields the next *column*. Bigger combs have several tables, each of which contributes one entry to a column. A [run-time comb](04-variable-base.md#run-time-comb) divides the scalar into parts, gives every part a table, and builds a column from one digit of each part. In vector code every lane sums a column, and a short chain, the *final combination*, then merges the lanes.

All of these values, and every partial sum too, are sums over sets of bit positions, and two disjoint sets never share their lowest position. So the lemma applies to any computation in which each bit position is used once, whatever the order and bracketing: an addition may use the incomplete formulas if the sizes of its operands, after the division by $2^j$, add up to less than $n$ ([addOkZ_sval_of_disjoint, addOkZ_digitSum](../proofs/NistP/Scalar/RecodeSigned.lean)). Such computations include paired windows (merged digits, in which two digits are added together before entering the chain), trees, and final combinations built from a doubling and then an addition. The recoding $K=2k-n$ over the point $G/2$ (the point whose double is $G$), where $K$ is odd and can be negative, falls under the lemma as well.

Three cases are left for the following sections: the last addition, steps that add the accumulator twice, and late additions in a comb whose operands together reach $n$ ([earlier_addition](../proofs/NistP/Scalar/CombPlain.lean)), which go to the [layout checker](#the-layout-checker).

## The last addition

The operands of the last addition are equal for at most one positive $K$ below $n$. Under either of two size conditions, stated below, and for any set of bit positions that excludes the top one, the only candidate is $n\oplus2M$, where $M$ is the mask of the bit positions added last. Whether the candidate lies below $n$ depends on a single bit of $n$.

Since the whole scalar enters the last addition, the sizes there can reach $n$. Write it as $A+D=K$, with $D$ the operand that lacks the top bit position (in a windowed chain, the lowest digit). The operands can be opposite only when $K=n$, meaning $k=0$, and that value is excluded. For them to be equal, $n$ has to divide $A-D$; this difference is $K$ with the signs of $D$ reversed.

When $K$ is positive, the sign at bit position $i$ is fixed by bit $i+1$ and the top sign is $+$; reversing a sign thus inverts a bit. Let $M$ be the mask that has ones at the bit positions of $D$; it has nothing to do with the M of operation counts. Writing $\oplus$ for exclusive or,

```math
A-D=K\oplus 2M,\qquad\text{so}\qquad A\equiv D \pmod n\iff K=n\oplus 2M .
```

This equivalence is valid whenever $2^L\le 3n$, because no odd multiple of $n$ other than $n$ itself can then occur ([last_addition](../proofs/NistP/Scalar/RecodeSigned.lean)). For $`K<n`$, the condition $M\le n$ is enough to make it valid at every $L$ ([last_addition_of_le](../proofs/NistP/Scalar/CombPlain.lean)). That leaves just one candidate for an exceptional scalar, $n\oplus2M$. For $K$ in $(0,n)$ this candidate is relevant only when it lies below $n$, and it does so if and only if the highest inverted bit of $n$ is 1 ([xor_lt_iff_testBit_log](../proofs/NistP/Scalar/CombPlain.lean)).

### Windows

Windows of $w$ bits invert bits 1 through $w$, so bit $w$ of $n$ is decisive, as [oddOps_ok_iff, badScalar_spec](../proofs/NistP/Scalar/WindowOdd.lean) show. That bit is 1 for six-bit windows on P-384. This gives the exceptional scalar $n-102$, which the inputs $102$ and $n-102$ both produce, and no other input fails ([six_bits_384_iff, six_bits_384_equal](../proofs/NistP/Scalar/WindowCases.lean)).

<img src="../figures/06-onebit.png" width="540" alt="At the top the low twelve bits of the order n of P-384, and below them the same bits with bits 1 to 6 inverted, which gives the exceptional scalar K = n minus 102 for w = 6. Below, for window widths w from 2 to 11 and both curves, bit w of n as a filled square (1) or empty square (0) and the difference K minus n as a bar on a logarithmic scale. P-384: +2, +10, -6, -38, -102, +26, -230, +282, +1306, -742. P-521: +6, -2, +14, +46, +110, +238, +494, +1006, -18, +2030. Negative differences go with filled squares: when K is less than n it is reached by k or n minus k, and when K is greater than n it is not reached.">

*Figure 6.1. The exceptional scalar for windows of 2 to 11 bits. It lies below $`n`$ at widths three and ten on P-521, and at widths four, five, six, eight and eleven on P-384 ([badScalar_table](../proofs/NistP/Scalar/WindowMul.lean)).*

Any odd group order obeys this rule. P-256 has an order ending in the bits 01010001: four- and six-bit windows there give an exceptional scalar below $n$, but five- and seven-bit windows give none ([output](arguments/last-addition/out/check.txt)).

### Columns

For fixed-base and run-time combs the last operand $D$ is a column. Its bit positions lie spread over the scalar, as do the bits of $n$ that $2M$ inverts ([column_last](../proofs/NistP/Scalar/SplitThm.lean)). On both curves the upper half of the order is all ones. When the highest inverted bit lies in that half, the exceptional scalar falls below $n$, well away from any value a test would try. If that bit is a zero in the lower half of $n$, or lies above the top of $n$ while $M\le n$, the last addition has no exceptional scalar.

<img src="../figures/06-barcode.png" width="540" alt="The bits of the orders n of P-384 and P-521 as bar codes on one axis of 528 bits; the upper half of each is solid. Under each, ticks mark the bits inverted by the mask of the last addition, in n ⊕ 2M, with a dot on the highest; an exceptional scalar below n exists if that bit is set in n. Red marks one exceptional scalar and blue none. P-384 with four bases and four-bit digits: bit 292 is set, one exceptional scalar; eight lanes of 48 teeth: bit 377 is set, one exceptional scalar. P-521 with 13 columns, lowest table last: bit 66 is set, one exceptional scalar; 2 columns, lowest table last: bit 11 is clear, none; eight lanes of 66 teeth: bit 521 is clear, none.">

*Figure 6.2. Bits of $`n`$ that the last operand inverts, for five layouts that end in an ordinary addition.*

The two combs in Figure 6.2 that are described by their columns pass through their tables in order with just one accumulator, and their last table has six teeth. As eight lanes on P-521 have 528 bit positions, their highest inverted bit lies above the top of $n$. Here are three exceptional scalars on P-384, for odd $K$ in $(0,n)$ and an ordinary last addition ([check384x4, check384x8w2](../proofs/NistP/Scalar/SplitPlans.lean), [p384_lanes8_double_add](../proofs/NistP/Scalar/CombCatalogue.lean)):

```
4 parts, 4-bit digits   ffffffffffffffffffffffe1ffffffffffffffffffffffe1c7634d81f4372ddf581a0dac48b0a77aecec196accc5296d
8 parts, 2-bit digits   fffffffffff9fffffffffff9fffffffffff9fffffffffff9c7634d81f4312ddf581a0db448b0a77aecea196accc52975
8 lanes, 48 teeth       fdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdc5614f83f6352fdd5a180fb04ab2a578eeee1b68cec72b71
```

When the digits encode $K=2k-n$, a value of either sign, the exceptional scalars come in pairs $k$ and $n-k$; for $M\le n$ the pair has $K=\pm(n\oplus2M)$ ([by hand](arguments/last-addition/README.md#scalars-of-either-sign)).

### Conditions

Both operands are finite if $`{|K|}<n`$, $`M<n`$ and $D$ contains bit position 0 ([manual argument](arguments/last-addition/README.md#finite-operands); Lean theorems [window_last](../proofs/NistP/Scalar/WindowOdd.lean) for windows and [column_last_select](../proofs/NistP/Scalar/SplitThm.lean) for run-time combs). Other layouts depend on the [layout checker](#the-layout-checker). For windows of $w$ bits, $L$ need not be bounded and $K$ may come from $[n,2n)$, since $`{|A-D|}<K+2^{w+1}<3n`$.

Outside the two size conditions, $2^L\le3n$ and $M\le n$, the difference $K\oplus2M$ can equal any odd multiple of $n$ below $2^L$. Each odd $m$ then gives a candidate $mn\oplus 2M$, which matters if it lies in the range of $K$, and at most one candidate is below $n$ ([last_addition_any, last_addition_unique](../proofs/NistP/Scalar/CombPlain.lean)). On P-384, a 49th tooth in eight lanes lifts the highest inverted bit above the top of $n$, as eight lanes do on P-521, but it makes $M$ exceed $n$ and is of no use when $K$ is odd in $(0,n)$ and the last step is an ordinary addition: the candidate for $m=1$ leaves the range, but the one for $m=3$ enters it ([eight_lanes_candidates](../proofs/NistP/Scalar/WindowCases.lean)).

### Related results

For odd windows, a comment in AWS-LC, in `crypto/fipsmodule/ec/p384.c`, carefully proves both directions of the claim that bit $w$ is decisive, and gives the scalar. It also notes the ones in the upper half of the order of P-384 and the case where a higher digit is added last. The sufficient half of the claim is Theorem 2 of Agievich ([2026/1881](https://eprint.iacr.org/2026/1881)).

For Booth digits (signed, zero allowed), the corresponding rule is proved in a comment in BoringSSL (`crypto/fipsmodule/ec/util.cc.inc`). A [program by Wuille](https://gist.github.com/sipa/868c39e29af9e8baf22845c8af2d316d) uses the same exclusive or to compute such scalars layout by layout.

For combs, section 2 of Agievich's paper ([2026/1881](https://eprint.iacr.org/2026/1881)) proves a helpful result: a signed comb that has one table and at least three more columns than teeth can fail only in its last addition. The paper further remarks that $n\equiv1\pmod4$ excludes this failure as well. According to the closed form, though, the bit that matters is the one above the highest tooth of the last column, rather than bit 1. Take $n=337$, two teeth and five columns. Then $K=275$ ends with $306+({-31})$, where $306\equiv{-31}$ ([comb_337](../proofs/NistP/Scalar/WindowCases.lean)).

Although the order of P-521 satisfies $n\equiv1\pmod4$, its combs with $t$ teeth and $\lceil521/t\rceil$ columns have an exceptional scalar for every $t$ that the condition on columns allows, from 2 to 21 ([output](arguments/last-addition/out/check.txt); [one_table_521](../proofs/NistP/Scalar/WindowCases.lean) up to 10). The remark rests on the proof of that paper's Theorem 2, which depends on digits below the radix. Such digits occur in windows but not in combs. To complete the result, test the bit above the highest tooth or use one of the methods in the next section.

## Removing the exceptional scalar

When windows are used and bit $w$ of $n$ is clear, nothing has to be done ([safe_makeOdd](../proofs/NistP/Scalar/WindowMul.lean)). Otherwise the exceptional scalar can be removed for the price of a handful of instructions on the scalar, one addition or a second formula. The layout dictates which method applies.

| method | cost | theorem | runs in |
|---|---|---|---|
| replace $n-z$ by $n+z$, then negate the result | a comparison and a masked addition on the scalar | [safe_avoid, safe_makeOddAway](../proofs/NistP/Scalar/WindowMul.lean) | routines |
| use a $K$ in $[n,2n)$, either $n+k$ or $2n-k$ | the top digit grows by a bit | [safe_makeOddHigh](../proofs/NistP/Scalar/WindowMul.lean) | [experiment](#routines-and-other-methods) |
| finish with a combined double-and-add, such as $(R+T)+R$ | a second formula if the loop does not use it | [fused_last](../proofs/NistP/Scalar/WindowOdd.lean) for windows; [combs](#c-rust-and-go-implementations) | main calls, routines, other methods |
| keep $K$ short and subtract $P$ at the end | one addition | [short_mul](../proofs/NistP/Scalar/WindowSchemes.lean) | routine |
| end with a shorter window | one addition and a few doublings | [oddOps_ok_iff](../proofs/NistP/Scalar/WindowOdd.lean) | routine |
| compute or store the result and select it | a comparison, and a doubling or a stored point | [column_last_select](../proofs/NistP/Scalar/SplitThm.lean), [Room.window_sum](../proofs/NistP/SmallBase/Math/WindowSum.lean) | routine, other method |
| make the last addition [complete](#two-base-points), following Bos et al. | a second formula and tests for zero | [before_last](../proofs/NistP/Scalar/WindowMul.lean) | count only |

### Replacing the scalar

Suppose the exceptional scalar is $n-z$. The point $[n+z]P=[z]P$ is the negative of $[n-z]P$, so we can compute with $n+z$ and negate the result. On P-384 with six-bit windows, $n-102$ is replaced by $n+102$ ([safe_avoid](../proofs/NistP/Scalar/WindowMul.lean)). On P-521 with ten-bit digits, $n-18$ is replaced by $n+18$ ([p521Ten](../proofs/NistP/Scalar/WindowSchemes.lean); count only). The routines for $[k]P$ on P-384 for AArch64, [in general registers](../code/small/gen/times384.go) and [in SVE2](../code/small/gen/svetimes.go), replace only $n-102$. The [routine in general registers for x86-64](../code/small/gen/times384x.go) uses $n+z$ for every $n-z$ with even $z$ under 256, so it tests for a range of scalars and not for one value ([p384SixAway](../proofs/NistP/Scalar/WindowSchemes.lean)).

Another option is to take $K$ in $[n,2n)$ for every scalar. Both methods are only for windows that have an exceptional scalar below $n$: such windows have none above $n$, while the others have theirs in $(n,2n)$ ([one_range_is_clean](../proofs/NistP/Scalar/WindowMul.lean)). On P-384 the replacement does not fit run-time combs or final combinations. For these the exceptional scalar is far below $n$, and $n+z$ has 385 bits and would need an extra digit ([output](arguments/last-addition/out/check.txt)).

### Ending with a combined double-and-add

In a *combined double-and-add*, the last doubling and addition, $2R+T$, are computed as the two sums $(R+T)+R$. In a windowed chain, the first sum adds the odd digit $T$ to $R$, an even multiple close to $K/2$, which is well away from $n$. The second sum cannot have equal operands unless $T=O$, and cannot have opposite operands unless $K\equiv0$. This ending leaves no exceptional scalar below $n$ for windows of two bits or more that are small relative to $n$ ([oddOpsFused_ok_iff](../proofs/NistP/Scalar/WindowOdd.lean)).

The tables of the [last section](#implementation) show that much of the code ends with a combined step. A comb built on the step $(R+A)+(R+B)$, in which $A$ and $B$ are the two halves of a column, ends this way by construction, and the portable backend and the three routines for $[k]G$ in general registers use such a comb. Nine of the ten [other methods](../code/small/C.md#other-methods-and-layouts) for ECDH end with another formula for $2R+T$, the step [through a parabola](#starting-from-2p), which fails only for $R=T$ or $2R+T=O$. In these methods $R-T$ is odd and below $n$ in size, and $2R+T=2k-n$ ([windows.c](../code/small/c/windows.c), [Room.window_sum](../proofs/NistP/SmallBase/Math/WindowSum.lean)).

A run-time comb with this ending has no exceptional scalar below $n$ if its digits have two bits or more, $2^L\le3n$ and, in the last column, $`{|R|}+{|T|}<n`$ for every choice of signs. P-384 in four or eight parts meets these conditions ([columnOpsFused_ok](../proofs/NistP/Scalar/SplitThm.lean), [fit384](../proofs/NistP/Scalar/SplitPlans.lean)). The [routine for $[k]P$ in floating point](../code/small/gen/open384.go) has eight parts and two-bit digits and ends this way. The size condition cannot be dropped: for $n=137$ with two parts and two-bit digits, $K=133$ ends with $R=90$ and $T={-47}$, and $R-T=n$ ([fused_137](../proofs/NistP/Scalar/WindowCases.lean)). One-bit digits can fail even when the size conditions hold ([output](arguments/last-addition/out/check.txt)).

Taking $K$ in $[n,2n)$ allows $K/2$ to approach $n$. For windows of $w\ge2$ bits with $`n>2^{w+2}`$, this ending then fails for exactly two scalars, $2n-e$ and $2n-3e$, where $e=(n+2^{w-1})\bmod2^w$ ([by hand](arguments/last-addition/README.md#a-combined-double-and-add-near-2n)). On P-384 with five-bit windows, $e=3$ ([fused_fails_near_2n](../proofs/NistP/Scalar/WindowSchemes.lean)).

### Shortening the scalar

On P-521, either $k$ or $n-k$ is less than $2^{520}$. We take that value, set its lowest bit, and subtract $P$ at the end if the bit was clear. With 520 bit positions in the recoding, every sum then remains below $n$, and so the lemma covers any layout in which each bit position is used once ([split_short, short_schedule_mul](../proofs/NistP/Scalar/SplitPlans.lean)). Shortening also saves the top digit when the window width divides 520. The [routine for $[k]P$ on P-521 with AVX2](../code/small/gen/times521.go) works this way, with 52 digits of ten bits. s2n-bignum shortens its scalar the same way.

The final subtraction is exceptional only when the short scalar is 1 or 0 ([short_correction](../proofs/NistP/Scalar/WindowMul.lean)). If it is 1, the result of the subtraction is not selected. The value 0 arises only from $k=0$ ([makeShort_spec](../proofs/NistP/Scalar/RecodeThm.lean)), which is excluded.

A [run-time comb](04-variable-base.md#run-time-comb) with four 130-bit parts can make the correction with a column (count only). An even short scalar becomes odd when $E=1+2^{130}+2^{260}+2^{390}$ is added to it if it is below $2^{519}$, and when $E$ is subtracted from it otherwise. An extra column in which every digit is 1 undoes the change. By hand: for an even scalar, its addition has equal operands only at $-2E$ modulo $n$ when $E$ is added and at $2E$ when $E$ is subtracted; both values are outside the corresponding ranges, and opposite operands need $k=0$. For an odd scalar the sum is not selected, but it fails at $E$, so its denominator must be kept separate from the denominator of the result.

### Ending with a shorter window

Only the width of the last window is decisive, so the chain can end with a narrower window, and no scalar needs to be replaced. On P-521 a single sign is enough. The 521 bit positions split into the lowest one and 52 paired windows of ten. Let $K$ be the odd one of $k$ and $k-n$, and let $t={\pm1}$ be its sign at bit position 0. The windows give $(K-t)/2$, at most $n/2$ in size, so the odd-digit lemma covers their additions. After the windows come a doubling and an ordinary addition of $[t]P$. Here $M=1$, and for a $K$ of [either sign](#columns) the candidates are $\pm(n\oplus2)$. Bit 1 of $n$ is clear, so they are $\pm(n+2)$, which is out of range. The cost is one addition, as with a short scalar, and one doubling, but afterwards neither the addition nor a negation is selected. The [routine for $[k]P$ on P-521 with IFMA](../code/small/gen/paired521.go) ends in this way ([Lean](../proofs/NistP/Routines/Ifma521/Times0Top.lean)). On P-384 bit 1 of $n$ is set, and a last window of three bits after six-bit windows is used instead, at a cost of one addition and three doublings ([p384SixThree](../proofs/NistP/Scalar/WindowSchemes.lean); count only).

### Selecting the result

At the exceptional scalar the two operands are equal, so the result is double either of them, and a mask can select it. Variable-base code computes this doubling on every call, and fixed-base code stores the point. The method applies to run-time combs and final combinations that end in an ordinary addition with an exceptional scalar. The [routine for $[k]P$ on P-384 with IFMA](../code/small/gen/split384.go) has four parts and four-bit digits and selects a doubling at the first scalar listed [above](#columns), which $k$ and $n-k$ share as their odd recoding. The [other method](../code/small/C.md#other-methods-and-layouts) SPLIT, a run-time comb in bytecode, selects a doubling at one pair of scalars on either curve. The fixed-base combs in the calls have no exceptional scalar, so none of them stores a result. The [layout checker](#the-layout-checker) either rejects the layout of another fixed-base comb or lists its exceptional scalars, and the results at those scalars can then be stored.

## Steps that add the accumulator twice

The fastest combs use combined steps all through the loop, not just at its end, for the multiplications they save ([chapter 3](03-addition.md#doubling-as-two-sums)). Such steps fall outside the lemma. A doubling done separately shifts the accumulator $R$ to bit positions other than those of the entry $A$ before the two are added. In $(R+A)+R$ the first sum adds $R$ on the bit positions it already occupies, and $A$ may occupy those same positions.

Under size conditions, something else can hold the operands apart: a bit position that only one of them uses, a start at $2P$, fixed signs at spare bit positions, or an offset in a table. Which of these suffices depends on the formula for the step. The [last section](#implementation) says which argument covers which comb in the code.

<img src="../figures/06-join.png" width="540" alt="Five double-and-add steps, each drawn as two strips of sixteen cells for the bit positions used by its operands; a cell is a term ±2i, and outlined cells are positions used by one operand only. Final combination of lanes by 2R plus A: bit positions 1, 5, 9, 13 and 0, 4, 8, 12, never equal or opposite. Final combination of lanes by (R plus A) plus R: both at 0, 4, 8, 12, equal or opposite for one sign pattern in eight. The same with the lowest digit of R tripled, covering bit positions 0 and 1: never. A four-bit window by (R plus T) plus R: R from bit position 3 up, T at 0 to 3: never. A comb column of four tables, (R plus A) plus (R plus B): R has all four teeth, A only two: never.">

*Figure 6.3. The bit positions that the two operands use in five kinds of step, for sixteen bit positions with every choice of signs tried; final combinations of lanes and comb columns appear at their first step.*

For the operands of the five steps in the figure to be equal or opposite, they must occupy the same bit positions. A bit position that belongs to one operand and not to the other separates them if the terms beneath it are too small to cancel it and the total size is below $n$ ([addOkZ_sval_of_lone](../proofs/NistP/Scalar/CombGeneral.lean)). A window of $w\ge2$ bits, as in the fourth row, has such a position: $R$ has been doubled $w-1$ times already, and the lowest position is used by the digit and nothing else ([oddOpsFused_ok_iff](../proofs/NistP/Scalar/WindowOdd.lean)). Bos et al. prove this case; [Hopwood](https://github.com/zcash/zcash/issues/3924) deals with digits $\pm1$ through a size argument.

Combining four lanes by $4R+T$, computed as a doubling and then a combined step $2(2R)+T$, is safe on the same grounds: because $2R$ is even and $T$ is odd, nothing is exceptional for $R\ne0$ while $`2{|R|}+{|T|}`$ and $`{|4R+T|}`$ stay below $n$ ([quad_step](../proofs/NistP/Scalar/CombSteps.lean)). The [routine for $[k]G$ on P-384 with IFMA](../code/small/gen/comb384.go) joins its lanes by such a step.

A comb step $(R+A)+(R+B)$, like the one in the last row, assigns each table of a column to either $A$ or $B$. The step is safe if $R$ already holds an entry taken from some table on each side, and if $`{|R|}+{|A|}`$, $`{|R|}+{|B|}`$, $`{|A|}+{|B|}`$ and $`{|2R+A+B|}`$ all stay under $n$ ([column_step](../proofs/NistP/Scalar/CombSteps.lean)). The reason appears once $R\pm A$ is expanded in terms of the teeth's weights. All its coefficients have absolute value under the ratio to the next tooth's weight, that ratio being $2^c$ with $c$ columns. Moreover, with no contribution from $A$ at the teeth of a table on $B$'s side, the coefficients there are odd. It follows that $R\pm A$ is non-zero, and its magnitude keeps it non-zero modulo $n$ too. The argument for $R\pm B$ is identical. For the third sum, equal operands would force $A=B$ and opposite ones would force $2R+A+B=0$, and the odd-digit lemma rules out both.

The first step calls for care: at that point $R$ has just a few entries. Suppose a comb on P-521 with four tables starts from an $R$ that is the sum of two entries with 13 teeth in all. Were $A$ drawn from these same two tables, it would equal $-R$ whenever all of their signs differ. That pairing fails for one scalar in $2^{12}$, the top signs always being different ([columns_7776_paired](../proofs/NistP/Scalar/CombCatalogue.lean) has such a scalar). The first column of the [routine for $[k]G$ on P-521 for AArch64](../code/small/gen/a64comb521.go) also has two entries, and the routine takes them from one table on each side.

### Starting from 2P

If a comb's accumulator starts at $2P$ and its columns are joined by the [double-and-add through a parabola](03-addition.md#addition-through-a-parabola), the comb has no exceptional scalar, provided the size conditions that follow hold. All combs of the Go implementation and the comb that [C and Rust](#c-rust-and-go-implementations) build within a call for a point seen once are of this kind. Going through the parabola yields a different formula for $2R+T$, one that stays correct at $T={-R}$. For finite $R$ and $T$, its denominator vanishes only when $T=R$ or $2R+T=O$ ([twice_add_ne_zero_iff](../proofs/NistP/Formulas/Over.lean)).

Consider a comb with $c\ge2$ columns and $t$ teeth $2^{cv}P$, so that $L=ct$, and identify each point with the integer that multiplies $P$. The columns $`T_j=\sum_{v<t}e_{cv+j}2^{cv}`$ are odd numbers of size at most $`B=\sum_{v<t}2^{cv}`$. For $j=c-1$ down to 0, each step is the double-and-add $R\leftarrow2R+T_j$ through a parabola, and it must avoid $R=T_j$, $2R+T_j=O$ and operands at $O$. The accumulator starts at $R=2$, and $K-2^{c+1}$ is recoded in place of $K=2k'-n$, where $k'$ is the [halved scalar](04-variable-base.md#signed-odd-digits); this requires $2^c\le(2^L-n)/2$. If $`B+2<n`$, then no step is exceptional for $`0<k'<n`$.

- $2R+T_j$ is odd. Where $j$ steps remain, it equals $`(K-\sum_{i<j}2^iT_i)/2^j`$. Its size is bounded by a weighted mean of $`{|K|}`$ and $B$, which keeps it under $n$. An odd number of size below $n$ is not a multiple of $n$. $T_j$ is such a number too, and $R$ is 2 or the result of an earlier step, so neither is ever $O$.
- In the first step $R-T_j$ is odd and of size at most $B+2$.
- At each later step $R-T_j$ is even and smaller than $2n$ in absolute value. Such a value is a multiple of $n$ only if it is zero. Expand it as $`\sum_v b_v2^{cv}`$. Each $b_v$ is even. After $`i<c`$ steps the starting value adds $2^{i+1}$ to $b_0$, and the signs shift this by at most $2^i$, leaving $b_0$ between $2^i$ and $3\cdot2^i$. Hence $R-T_j\equiv b_0\not\equiv0\pmod{2^{c+1}}$.

The cost is one more step than a chain that begins at the top column, and one stored point. The start acts as an [offset](#an-offset-on-p-384) held in the accumulator only, so, unlike an offset in a table, it needs no larger table. The argument does not depend on the bits of $n$ or on how the teeth are divided among tables, and the last step is like all others ([Fits.steps](../proofs/NistP/SmallBase/Math/Rows.lean); [all scalars on small orders](arguments/small-comb/out/steps.txt)). [Hopwood's chain](https://github.com/zcash/zcash/issues/3924) for digits $\pm1$ begins at $2P$ too, with a single tooth and two chords per step.

### Final combination of eight lanes

When eight lanes share their tables, their sums can come out opposite, and on such sums the step $(R+A)+R$ fails. Combining them through the parabola is safe once spare bit positions (on P-521) or a suitable offset (on P-384) are in place. The lanes are the columns of a comb joined from the top column down, and the theorems hold for any number of lanes, so nothing here depends on vector registers. Both methods run in the main calls of C and Rust, where the backends in assembly join in this way the columns of stored tables that are read under secrets, that is, by the digits of a secret scalar.

Lane $j$ of an eight-lane comb places its teeth at positions $j$, $8+j$, $16+j$, and onward. Taking its lowest tooth as the starting point, the lane sums to $A_j=\pm1\pm256\pm256^2\pm\dots$ times the base point. Horner's rule combines the lanes, applying $R\leftarrow2R+A_j$ from the top lane downward. If each step is done as a doubling and then an addition, the lemma covers the whole combination up to the last addition. A combined step is shorter. For affine $A$, the form $(R+A)+R$ needs [18 multiplications](../formulas/catalogue/addition/dadd-chords-13m5s.formula), where the textbook [doubling](../formulas/catalogue/standard/dbl-jac-3m5s.formula) and [mixed addition](../formulas/catalogue/standard/madd-jac-7m4s.formula) for $a={-3}$ need 19.

Every lane, however, takes its entries from the same tables. The sums of two lanes take the same form at the same bit positions (Figure 6.3, second row), and if all their signs differ, the two sums are opposite. For P-521, whose lanes have 66 teeth each, this happens for one scalar in $2^{65}$, as the top signs of the two top lanes always differ (see below). Random tests will never hit such a scalar, yet one is easy to write down. Take $K=256^{65}+\dots+256+1$: the top lane has every sign $+$, the other lanes every sign $-$, and $R={-A}$ at each of the seven steps ([eight_lanes_opposite](../proofs/NistP/Scalar/CombSteps.lean); [both curves](arguments/exceptional-scalars/out/scalars.txt)).

With the [parabola](#starting-from-2p), $A={-R}$ does no harm, and only $A=R$ and $2R+A=O$ have to be avoided. With the multiples $R$, $A$ and $2R+A$ odd and below $n$ in size, the first condition, $A=R$, is the only one that can occur. Expand $R-A$ in powers of 256, one coefficient per tooth. If the signs are free, all of these coefficients can be zero at once. Each of the two methods forces one of them to be non-zero.

<img src="../figures/06-tops.png" width="540" alt="Two groups of three strips of sixteen bit positions, for R, A and R minus A, with teeth at bit positions 0, 4, 8 and 12, showing how R = A is excluded when combining lanes. Above, spare bit positions: the top sign is fixed, plus in R and minus in A, so R minus A has the coefficient 2 there and is nonzero. Below, an offset at bit position 3, half the weight of the second tooth, plus in R and minus in A: 8 plus 8 adds 1 at bit position 4, where the coefficient becomes odd.">

*Figure 6.4. Both methods for four lanes and sixteen bit positions, shown at the first step; every choice of signs and every step is tried. Here a non-zero coefficient below 16, which is the ratio of the weights of adjacent teeth, cannot be cancelled.*

#### Spare bit positions on P-521

The eight lanes of P-521 span 528 bit positions, seven more than needed, and this means the top signs are not free. An odd number whose absolute value is below $2^{521}$ begins with $s(2^{527}-2^{526}-\dots-2^{520})=s2^{520}$. Its sign $s$ sits at the top bit position, and $-s$ sits at each of the seven beneath it. Those eight positions are the top teeth of the eight lanes: $s$ in the top lane and $-s$ in every lower one.

The accumulator $R$ begins as the top lane, with coefficient $s$ at that tooth. Because $2s-s=s$, it still has that coefficient after every step. Hence $R-A$ has the coefficient $2s$ at that tooth. Its lower coefficients are at most 128 in absolute value and together contribute less than $2^{520}$, which gives $`0<{|R-A|}<3\cdot2^{520}<2n`$. Being even, $R-A$ is not divisible by the odd number $n$. Lean proves the claim for any number of lanes and teeth, provided $n$ meets a condition on its size ([spare_lanes, eight_lanes_fit](../proofs/NistP/Scalar/CombSteps.lean)), while the layout checker covers the additions inside the lanes ([Lean](../proofs/NistP/Scalar/CombInstances.lean)). The main calls have eight columns of 66 teeth or ten columns of 53 teeth, so in both cases the top teeth are at bit position 520 and above. The [routine for $[k]G$ in eight lanes](../code/small/gen/wide521.go) has the layout with eight columns of 66 teeth.

#### An offset on P-384

P-384's lanes occupy all 384 bit positions, and every sign is free. [Halo 2](https://zcash.github.io/halo2/design/gadgets/ecc/fixed-base-scalar-mul.html) places an offset in its tables to keep an accumulator clear of $O$ and of an equal entry. For a digit $d$ at $8^i$ it stores $(d+2)8^i$.

Lanes that share their tables can also be kept apart by an offset. We put a constant into one table, where it acts as a tooth with fixed signs. Write $`a_j=\sum_v e_{8v+j}256^v`$ for the sum of lane $j$ without offset, counted in multiples of the comb's base point, either $G$ or $G/2$. The top lane adds $a_7+128$, and each other lane adds $a_j-128$. As $2\cdot128-128=128$, the offset $+128$ stays in the accumulator, and 128 is taken off the scalar beforehand. In $R-A$ the offsets sum to 256, the weight of a lane's second tooth. They raise that tooth's coefficient by one, turning it from even to odd.

More precisely, just before lane $j$ is added, the accumulator without offset equals $`r=\sum_{i>j}2^{i-j-1}a_i`$. The difference can be written $`r-a_j=\sum_v d_v256^v`$. Each $d_v$ is an odd number of absolute value at most 127 minus a sign, which makes it even with $`{|d_v|}\le128`$; moreover, $`{|r-a_j|}+256<n`$. Suppose $`r-a_j={-256}`$. Then $d_0=0$, and the even number $`\sum_{v>0}d_v256^{v-1}`$ would equal $-1$. This is impossible, as [offset_join](../proofs/NistP/Scalar/CombGeneral.lean) shows; [offset_lanes](../proofs/NistP/Scalar/CombSteps.lean) is the whole argument.

In exchange, the table with the offset has to store both signs of its top tooth, bringing the total [from 256 to 288 points](arguments/small-comb/out/counts.txt). The offset is $2^{c-1}$ for $c$ columns, and the main calls use 128 with eight columns and 8 with four columns. The layout [`p384_ifma512_base`](../proofs/NistP/Scalar/CombData/P384Ifma512Base.lean) is one of the [layout files](#layout-files) read by the layout checker, and it uses the offset 128, verified in [Lean](../proofs/NistP/Scalar/CombInstances.lean). For the offsets 0, 64 and 192, some scalar is exceptional ([other_offsets_fail](../proofs/NistP/Scalar/CombOffsets.lean)); among the even offsets up to 256, the untrusted Python version of the checker ([below](#layout-files)) accepts those from 66 to 190 ([output](arguments/comb-offsets/out/offsets.txt)).

### Other offsets

Some of the [layout files](#layout-files) hold further layouts with offsets. Here the offsets are expressed in multiples of the comb's base point unless $G$ is written. The layout checker certifies all of them ([Lean](../proofs/NistP/Scalar/CombInstances.lean)). They run in an [experiment](#routines-and-other-methods), not in the calls.

| layout file | offset | reason |
|---|---|---|
| [p384_ifma512_zen5_large](../proofs/tools-schedule/schedules/p384_ifma512_zen5_large.json), two groups of four lanes | 8 | four columns remain once the groups are added, as in the main calls with four columns |
| [p384_avx512f_base](../proofs/tools-schedule/schedules/p384_avx512f_base.json), eight lanes | an irregular number $T$ of 188 bits, added to the top lane and subtracted from the others | $2T$, the sum of the offsets in $R-A$, has no expansion in base 256 with even digits of size at most 128, because the lowest digit must be 96 and the next digit is then odd |
| [p521_avx2_base_large](../proofs/tools-schedule/schedules/p521_avx2_base_large.json), [p521_ifma256_base_gnr_large](../proofs/tools-schedule/schedules/p521_ifma256_base_gnr_large.json), four lanes of two columns | top tooth $2^{520}/43$, signs $+-+-+--+$ from the lowest position up, times the sign at bit position 520 | $1-2+4-8+16-32-64+128=43$ |
| [p384_ifma512_base_x8](../proofs/tools-schedule/schedules/p384_ifma512_base_x8.json), one scalar to a lane | $2^{385}$ in each entry of one table | two columns, $1+2=3$, so the signs sum to $2k+3n-3\cdot2^{385}$; without the offset, each recoding $2k+mn$ that fits 386 signs ($m=-3,-1,1$) makes the last addition a doubling for one or two scalars |
| [p521_ifma512_base_x8](../proofs/tools-schedule/schedules/p521_ifma512_base_x8.json), one scalar to a lane | $-G/63$ in each entry of one table | six columns, $1+2+\dots+32=63$ |
| [p384_ifma256_base_large](../proofs/tools-schedule/schedules/p384_ifma256_base_large.json), four lanes | lowest digit of the top lane counts three times, as in Figure 6.3 | $R\pm A$ is [non-zero modulo 32](programs/step_cases.py); 16 extra entries |

The layout [p384_ifma128_base_large](../proofs/tools-schedule/schedules/p384_ifma128_base_large.json) has two lanes and one more tooth, of weight 2, which has opposite signs in the two columns of a lane; it adds 10 in all, which is subtracted from the scalar beforehand. One pair of exceptional scalars remains, in the last addition, and the results for this pair must be selected. The step $(R+A)+R$ by two chords can combine eight lanes on P-521 if the top tooth is $2^{520}/159$ and the signs, from the lowest lane up, are $+,+,+,+,-,+,0,+$ ([Lean](../proofs/NistP/Scalar/CombCatalogue.lean); the same experiment).

## The layout checker

There are too many possible combs to treat each by hand, and a scalar that occurs once in $2^{65}$ is beyond the reach of any random test. Bos et al. make fixed-base tables safe by masked complete additions, which are correct for any layout and any scalar but [add overhead](#alternatives). As Agievich shows, a comb that has [one table and enough columns](#related-results) can do without them in all additions preceding the last.

It is also possible to compute whether some scalar, however rare, makes an addition exceptional. The layout checker does this for one layout at a time, and either rejects the layout, as it does whenever it cannot settle a step, or lists its exceptional scalars. Lean proves that the checker is sound ([accepts_sound](../proofs/NistP/Scalar/ScheduleSound.lean)), and Lean's kernel runs it on the [layout files](#layout-files), which are data descriptions of the layouts to be checked. The claim that the code follows the checked layout is a separate one and is treated in the section on the [routines](#routines-and-other-methods).

The note has 39 such files, named after the [multipliers and vector widths](01-problem.md#multipliers-and-backends) that they suit, not after the layouts that the backends themselves use. All are accepted with exact lists of exceptions ([Lean](../proofs/NistP/Scalar/CombInstances.lean)), and a second check in Lean that does no search, [exact_on_code](../proofs/NistP/Scalar/CombExactAll.lean), finds the same lists. In five of them the last addition has exceptional scalars, one pair in each file. All five are on P-384; three are fixed-base combs and two are run-time combs. For one of the three fixed-base combs, [exceptional_points](../proofs/NistP/Models/P384Ifma128/Exceptional.lean) gives the two points to be stored. A separate catalogue of layouts ([Lean](../proofs/NistP/Scalar/CombCatalogue.lean)) records the exact exceptions of 22 layouts and, for four *near misses*, a scalar that fails. A near miss is a layout that gives $[k]G$ under the group law but is refused by the second check.

### Criterion

Take an addition in which the two operands, between them, use each bit position of a set exactly once, with signs chosen freely. The sum and the difference of the operands are each a signed sum over the set, and we want to know whether such a sum $V$ can be a multiple $mn$. Let $S$ be the mask with ones at those bit positions. In $V+S$ the terms with sign $-$ cancel and the others double, giving $V+S=2\sum_+2^i$, with the sum taken over the bit positions of sign $+$. So the operands are equal or opposite modulo $n$ for some choice of signs ([exists_signs_iff](../proofs/NistP/Scalar/CombPlain.lean)) if and only if

```math
\frac{mn+S}{2}\ \text{ is an integer with all its ones inside } S,\ \text{ for some } m \text{ with } {|m|}n\le S .
```

The condition never holds for $m=0$: $S/2$ either is not an integer or has a one below the lowest bit position of the set. The odd-digit lemma corresponds to the case where no nonzero $m$ can be reached, and the last addition to the case where $S$ is full. The theorem [splitCheck_spec](../proofs/NistP/Scalar/SplitThm.lean) gives the exact list of exceptional scalars for every layout that a check of these two cases accepts. A [program by Wuille](https://gist.github.com/sipa/868c39e29af9e8baf22845c8af2d316d) (2022) tests this criterion on all the additions in the libsecp256k1 comb. The generator of the shared assembly [tests it](../code/small/gen/signs.go) on the combs and chains of its IFMA routines, allowing repeated bit positions, and stops if an addition can fail for a scalar that the routine does not treat.

### Layout files

The additions where $S\ge n$ without $S$ being full go to the layout checker, which can also deal with repeated bit positions, offsets and the range of $K$. The checker's input is a *layout file*, a data description of the multiplication that lists the tables, the table lookups and the group operations. Attached to each operation are the relations its formula excludes, such as $A=R$. All values are affine forms in the bits of the recoded scalar. The checker takes each pair of an excluded relation and a reachable multiple of $n$ and solves the equation bit by bit, from the lowest power of two upward; anything it cannot settle is rejected. Denominators are [outside its model](../proofs/tools-schedule/SCHEDULE.md#common-denominators), and lanes that the code leaves idle are left to the proof of each routine.

Thanks to the [file format and a fast untrusted tool](../proofs/tools-schedule/SCHEDULE.md), another layout can be tried in seconds. As an example, the final combination of eight lanes on P-384, treating the sum in each lane as one entry with 48 teeth, looks like this:

```python
from schedule import Builder, Schedule          # proofs/tools-schedule
B = Builder("join", "p384", {"kind": "odd", "digits": 384})
T = B.table([1 << 8 * u for u in range(48)])
A = [B.look(T, [8 * u + j for u in range(48)]) for j in range(8)]
R = A[7]
for j in range(6, -1, -1):
    R = B.add(B.dbl(R), A[j])                   # or B.dbladd(R, A[j])
S = Schedule(B.done())
for step, relation, x in S.check():
    print(step, relation, x and hex(S.scalars(x)[0]))
```

The tool reports one relation for `0202…fe02`: equal operands in the last step. This scalar equals $n$ minus `fdfd…2b71`, the scalar listed [above](#columns). The tool rejects all seven steps of the `dbladd` variant, $(R+A)+R$; each of them has too many solutions to be listed.

### Changing a layout

The outcome depends not only on how the teeth are arranged but also on the order of the additions and on the formula for $2R+T$. Any change to these means running the checker again. Take, say, a comb on P-521 with two columns of 44 table entries. If the entries are added in pairs and then in a chain, no scalar is exceptional. Putting two levels of a tree ahead of the chain makes one pair of scalars fail. Full trees, like the first arrangement, have no exceptional scalar ([pairs_2x6, fours_2x6, tree_2x6](../proofs/NistP/Scalar/CombCatalogue.lean)).

The exceptional scalars of the layout in use, and of layouts near it, are good test vectors, because random tests and tests of edge values are unlikely to hit them. A compile-time assertion can express the condition on the last addition, that $n\oplus2M$ is out of range, but it does not replace the checker. The generator applies this test for $[k]P$ on P-521 for AArch64, and for the two such routines on P-384 it tests the low bits of $n$ that make $n-102$ the scalar to be replaced. The assertion does not see earlier additions: in a layout without spare positions whose last operand covers one bit position $j\ge1$ below the top, the addition before it has opposite operands for $K=n-2^j$ whenever bits $j$ and $j+1$ of $n$ differ (a case of [earlier_addition](../proofs/NistP/Scalar/CombPlain.lean)).

## Two base points

When the scalars are secret, a computation on two base points needs one complete addition. The arguments up to here are about multiples of one point, and they do not carry over to two. In a double-scalar multiplication $[k_1]G+[k_2]P$, it is the caller who chooses $P$, and the caller may know its discrete logarithm. Whatever finite multiple of $P$ is in the accumulator at the first addition of an entry from $G$'s table, some valid $P$ makes that addition exceptional, as [mixing_is_exceptional](../proofs/NistP/Scalar/WindowDouble.lean) shows. For this reason the two multiples are [computed separately](04-variable-base.md#double-scalar-multiplication) and then joined by an addition that is correct for every pair of points.

Bos et al. show in their appendix C.1 how this addition can be made cheap, and [blst](https://github.com/supranational/blst) implements the idea in `src/ec_ops.h`, for 13M + 5S in Jacobian coordinates. The chord and the tangent share everything but the fraction that gives the slope. Both fractions can thus be computed, one of them picked with a mask, and the same formula applied in either case. Opposite points give a denominator of zero. If an operand is at infinity, the other one is selected.

XYZZ coordinates hold $Z^2$ and $Z^3$ rather than $Z$. In them the addition needs 13M + 2S, one multiplication beyond the incomplete addition; its entry in our [formula catalogue](../formulas/README.md) is [`xyzz-complete-13m2s`](../formulas/catalogue/addition/xyzz-complete-13m2s.formula), proved for all pairs of points ([Lean](../proofs/NistP/Formulas/Addition/XyzzComplete13m2s.lean)). In terms of $x=X/ZZ$ and $y=Y/ZZZ$, with $ZZ^3=ZZZ^2$ and $a={-3}$, and without the final selections for an operand at infinity, the formula reads

```
T = ZZ1·ZZ2    TT = ZZZ1·ZZZ2    U1 = X1·ZZ2    U2 = X2·ZZ1    S1 = Y1·ZZZ2    S2 = Y2·ZZZ1
D = 3·(U1 − T)·(U1 + T)          H = U2 − U1    R = S2 − S1
(H, R, c) = (2·S1, D, 0) if H = R = 0, else (H, R, 1)          by masks
HH = H²        RR = R²
J = H·HH       V = U1·HH         ZZ3 = T·HH                    X3 = RR − 2V − c·J
ZZZ3 = TT·J    Y3 = R·(V − X3) − S1·J
```

Only $X_3$ uses the mask $c$: there, $2V+J$ stands in for $(U_1+U_2)H^2$. Masking $J$ at each of its uses would be wrong: $ZZZ_3$ would vanish for equal points. Since the tangent depends on $a$, the two points have to be mapped back first from their isomorphic curves ($y^2=x^3+aF^4x+bF^6$ for a point at [scale](../README.md#background) $F$).

This addition is performed just once in a call, so a form that is compatible with the surrounding code can justify a few extra multiplications. [One such form](../formulas/catalogue/standard/jac-add-unified.formula) takes Jacobian inputs and costs 14M + 5S. That makes 19 multiplications. Computing both the sum and the double and then selecting one takes [24](../formulas/catalogue/standard/add-jac-masked.formula), or 23 if $Z_1^2$ is computed once. Whenever the $x$-coordinates are equal this form uses the tangent. As a result, opposite points produce a finite dummy value together with a flag, and the inversion is never given a zero ([addUnified_spec, join_Z_ne](../proofs/NistP/Protocol/ShellFormulas.lean)). The [formula of Renes, Costello and Batina](../formulas/catalogue/standard/add-complete-rcb-12m.formula) would serve here as well. Although it needs no test inside the addition, the $Z=0$ it returns for opposite points must be checked before the inversion.

None of the calls multiplies two points by secret scalars. An [experiment](../bench/ablations/double-base/README.md) does this in one bytecode program, with either form of the addition. In the Jacobian form it uses dummy values for zero scalars; the point that a dummy value gives can also be equal or opposite to the other multiple, and the form covers this case ([mul2_eq, results_finite](../proofs/NistP/Protocol/Shell.lean), in a model). Relative to the chord alone, the complete addition in XYZZ coordinates costs 0.3 to 2% of the call, and the Jacobian form costs up to 2% more (Ice Lake, Granite Rapids, Zen 4).

## Public inputs

In signature verification the points are chosen by an adversary, and no proof can exclude the exceptional cases. The inputs are public, though. A failure can therefore be caught after the fact and the computation repeated. Just one test at the end is sufficient, which leaves the verification loops of chapter 8 free of tests.

The denominator $Z$ is multiplied by some factor at every step, and a step that goes wrong makes it zero. Adding an affine point gives $Z_3=Z_1H$ apart from a constant factor, with $H$ the difference of the two $x$-coordinates over their denominator; in every case that goes wrong, $H=0$ or $Z_1=0$. A doubling gives $Z_3=2YZ$. A common denominator is a product of differences, and it too is multiplied into $Z$. Once $Z$ is zero it stays zero, and $Z\ne0$ at the end proves that every step was correct ([sticky_run, run_exact](../proofs/NistP/Protocol/Sticky.lean)). These two theorems apply to every step with this property, and [jacobianOps](../proofs/NistP/Protocol/Sticky.lean) and [tangentOps](../proofs/NistP/Protocol/StickyTurn.lean) instantiate the formulas ([dbl_step, add_step](../proofs/NistP/Protocol/StickySteps.lean)). Montgomery ([1987](https://doi.org/10.1090/S0025-5718-1987-0866113-7), section 10.3.1) and Izu and Takagi ([PKC 2003](https://doi.org/10.1007/3-540-36288-6_17), section 2.3) both observe that the zero persists.

An outcome of $Z=0$ is inconclusive and must never be taken to mean that the sum is $O$. In that case the answer comes from a complete method. The cost of the slow path that a sender can force is worked out in [chapter 8](08-verification.md#worst-case-inputs). A check whose expected result is $O$ ends one addition early. After the test $Z\ne0$, it tests whether the accumulator agrees with the negative of the last point in both coordinates ([runDown_ending](../proofs/NistP/Protocol/Columns.lean), [jacobian_eq_neg_iff](../proofs/NistP/Protocol/Sticky.lean)). The further calls with [half-size scalars](08-verification.md#half-size-scalars) finish with this comparison. Any doublings that follow the last addition may be omitted, because a point of odd order that doubles to $O$ is already $O$ ([ending_iff](../proofs/NistP/Protocol/Sticky.lean)).

There are denominators that can never be zero. Written as rational functions of $x$, the $x$-coordinates of $2P$ and $3P$ have the denominators $4f$ and $`\psi_3^2`$, where $f=x^3-3x+b$ and $`\psi_3=3x^4-18x^2+12bx-9`$. Any $x$ is the $x$-coordinate of a point either on the curve or on its quadratic twist. The orders of the two groups are prime to 6 ([twistOrder_prime, twistOrder_eq](../proofs/NistP/Spec/Facts.lean)), and consequently $`f`$ and $`\psi_3`$ are nonzero at every $x$. These multiples can thus be computed while it is still unknown whether $x$ is valid ([cubic_ne_zero](../proofs/NistP/Spec/Twist.lean), [psi3_ne_zero](../proofs/NistP/Spec/Facts.lean)). This argument is about denominators alone. A method that takes nothing but $x$ as input must still [reject points of the twist](04-variable-base.md#ecdh-from-the-x-coordinate).

<details><summary>Common denominators left out of Z (count only)</summary>

The final test detects some, but not all, zeros of a common denominator that is not multiplied into $Z$. The code [does not depend on this](C-dead-ends.md).

If a common denominator is zero without being multiplied into $Z$, the isomorphic curve degenerates into the cusp $y^2=x^3$, or $N^2=4X^3$ with $N=2Y$. When the zero arises in the level that produces a chain's entries, every result of that level lies on the cusp; apart from those of one colliding pair, all of them are $(0,0)$. Doublings preserve the relation, an addition of $(0,0)$ yields $N=0$, and the doubling after it gives $Z=0$.

The final test therefore still detects the failure in a chain of three or more entries in tangent coordinates with a doubling before each addition, provided the first two entries come from different pairs of the level ([level_zero, level_chain_zero](../proofs/NistP/Formulas/Cusp.lean)). The failure can slip past the test in a chain of two entries, in a chain of three where only the last entry is $(0,0)$ ([two_entries, three_entries](../proofs/NistP/Formulas/Cusp.lean)), and when the zero occurs at a lower level ([example](programs/step_cases.py)).

</details>

## Alternatives

Other approaches to exceptional cases need additional multiplications, selections or table space.

| approach | drawback | might win if |
|---|---|---|
| complete formulas at every step | 91 multiplications per six-bit window rather than 59, with an affine table (see below) | compact code or a short review matters most, or there are many base points |
| masked complete additions in a comb (Bos et al.) | a mixed addition takes 11 multiplications and the masking on top; an addition in a tree over common denominators takes 7 to 8 | layouts change too often to be certified by the checker |
| Booth digits (signed, zero allowed) | each addition, those inside a tree included, needs selections for $O$, and at some widths the last addition [still has an exceptional scalar](../proofs/NistP/Scalar/WindowBooth.lean) | an existing Jacobian chain cannot change its table format |
| a lowest digit of either parity, on a short scalar (P-521) | removes the final subtraction, but adds 17 entries at five bits, and only some orders of the additions are safe | fixed tables have room to spare |

In an experiment in scalar code, which uses the same field arithmetic for both versions and searches their instruction schedules in the same way, the time of $[k]P$ on P-384 grows by a factor of 1.77 to 1.79 when complete formulas replace the incomplete ones, with the [doubling in tangent coordinates](02-doubling.md#tangent-coordinates) as the baseline. For P-521 the baseline is the [seven-multiplication doubling](02-doubling.md#seven-multiplications), and the factor is 1.71 to 1.75 (timed on Zen 4, Ice Lake and Granite Rapids; [method](../bench/ablations/scalar/README.md), [measurements](../bench/ablations/results/ice-lake/scalar.csv)).

Renes et al. measure their formulas inside OpenSSL's scalar multiplication, where the ECDH time on P-384 rises by a factor of 1.41 over OpenSSL's incomplete formulas, and on P-521 by a factor of 1.44. [Chapter 1](01-problem.md#comparison-with-edwards-curves) gives operation counts for the complete formulas, quotes the timings of [2019/1166](https://eprint.iacr.org/2019/1166) and describes a way to reduce the cost of completeness. The formulas of Renes et al. depend on $b$, which raises the cost of common denominators.

<details><summary>Safe orders for a lowest digit of either parity (count only)</summary>

What follows is a hand argument for five-bit digits. The lowest digit is the residue of $k+32$ modulo 64 in the range $-31$ to 32, replaced by 64 when that residue would be zero. All other digits are odd, and the top one may be negative. When $`k<2^{520}`$, the digits with their weights add up in absolute value to at most $`2^{520}+32<n`$. An addition can then be exceptional only when a signed sum of digits is 0 as an integer. This can happen only if digit 0 equals 32 and the operands together cover precisely the digits 0 through some $j$. It follows that an order is safe when two conditions hold. First, no sum ahead of the last addition covers precisely the lowest digits. Second, the lowest and highest digits fall in the same operand of the last addition, where opposite operands would require $k=0$ and equal ones a negative top digit; digit 0 equals 32 only for $`k\ge64`$, where the top digit is positive. A simple chain is unsafe: for $k=64$ its last step is $32+32$. Exhaustive runs on small layouts confirm the argument ([output](arguments/alternatives-points/out/orders.txt)) and find no other safe order ([program](programs/step_cases.py)).

</details>

## Implementation

### C, Rust and Go implementations

The programs of the C and Rust implementations and the code of the Go implementation use [signed combs](05-fixed-base.md#c-rust-and-go-implementations). In the tables, and inside any one column, each addition takes as operands sums over disjoint sets of teeth, a case the odd-digit lemma handles. The layouts differ in how the columns are joined, and each join has one argument. No scalar in $[1,n-1]$ is exceptional.

| join | runs in | argument | theorem |
|---|---|---|---|
| $2R+T$, [from $2P$](#starting-from-2p) | main calls: all of them in the Go implementation; in the C and Rust implementations, those for points seen once. [Other layout](../code/small/C.md#other-methods-and-layouts) START | [curve.c](../code/small/c/curve.c), at `shapes`; [comb.go](../go/comb.go), at `sum` | [rows_secret](../proofs/NistP/SmallBase/Math/Rows.lean) |
| $2R+T$, [from the top column](#final-combination-of-eight-lanes) | main calls in the C and Rust implementations: stored tables read under secrets, in the backends in assembly. Other layouts EIGHT, TOP | [layouts.c](../code/small/c/layouts.c) | [rows_top](../proofs/NistP/SmallBase/Math/Layouts.lean) |
| [$(R+A)+(R+B)$](#steps-that-add-the-accumulator-twice) | main calls in the C and Rust implementations: stored tables read under secrets, in the portable backend. Other layouts SUMS, FOURS | [layouts.c](../code/small/c/layouts.c) | [rows_two](../proofs/NistP/SmallBase/Math/Layouts.lean) |

The combs of verification start from twice a point as well, except those with per-key tables on P-521 in the C and Rust implementations: there, spare bit positions let them start at the top column by default.

As mathematics, each argument is proved for every layout of its kind that meets the conditions, with tables at any non-zero scale ([Room.spaced](../proofs/NistP/SmallBase/Math/Plan.lean) for the tables, [product_spec](../proofs/NistP/GoSmall/Math/Ecdsa.lean) for the model of the Go implementation). For the layouts in use, Lean's kernel decides the conditions (definitions [Dump.Fine](../proofs/NistP/Small/Main.lean) for the C and Rust implementations, [Use.Ok](../proofs/NistP/GoSmall/Trace/Main.lean) for the Go implementation).

Tests in [C](../code/small/tests/program_test.c) and in [Go](../go/comb_test.go) recheck the conditions and should be run after any change; in C the test uses the stronger conditions $`4B<3n`$ on the largest column $B$ and $`4B<n`$ for two sums. In addition, `make check-layouts` [writes a layout file](../code/small/tools/schedules.py) for each layout of layouts.c and runs the untrusted tool on it, with three controls that are required to fail.

Further theorems extend the argument to the code, within our models of the processor and of the source text. For C, some of them are limited to [listed cases](../SOUNDNESS.md#c-and-rust-implementations), and parts of the interfaces between layers are trusted ([basis](../SOUNDNESS.md#trusted-base), [limits](../SOUNDNESS.md#limitations)).

Code that handles secrets also guards against a zero final denominator, so a failed addition would make the call fail. The C and Rust implementations test it without a branch. The Go implementation returns an error (in signing, by rejecting the resulting $r=0$) or, in the methods that return the public key, panics. Two base points occur together only in [verification](08-verification.md#implementation) and in the further calls on public data.

### Routines and other methods

Each of the sixteen [routines](../code/small/gen/README.md#routines) has its digits and its argument in its generator file. The table shows how each routine avoids exceptions at the end of the computation. For the designs, see [appendix A](A-lifting.md#design-of-the-routines).

| method | P-384 | P-521 |
|---|---|---|
| every step is $(R+A)+(R+B)$ | $[k]G$ in general registers, [x86-64](../code/small/gen/base384x.go) and [AArch64](../code/small/gen/a64comb384.go) | $[k]G$, [AArch64](../code/small/gen/a64comb521.go) |
| the ordinary last addition has no exceptional scalar | | $[k]G$ [with IFMA](../code/small/gen/comb521.go); $[k]P$ in general registers, [x86-64](../code/small/gen/times521x.go) and [AArch64](../code/small/gen/a64times.go) |
| the last step is a combined $4R+T$ | $[k]G$ [with IFMA](../code/small/gen/comb384.go); both routines [in floating point](../code/small/gen/open384.go) | |
| spare bit positions | | $[k]G$ [in eight lanes](../code/small/gen/wide521.go) |
| the scalar is replaced | $[k]P$ in general registers, [x86-64](../code/small/gen/times384x.go) and [AArch64](../code/small/gen/times384.go); $[k]P$ [in SVE2](../code/small/gen/svetimes.go) | |
| the scalar is short | | $[k]P$ [with AVX2](../code/small/gen/times521.go) |
| the last window has one bit | | $[k]P$ [with IFMA](../code/small/gen/paired521.go) |
| the result is selected | $[k]P$ [with IFMA](../code/small/gen/split384.go) | |

The theorems on the routines cover formulas and table lookups ([chapter 14](14-assurance.md#routines)). Each of them gives the multiple, with a non-zero denominator, for every scalar in $[1,n-1]$, and the argument on its layout enters in one of three ways.

- Four use the theorem on a layout file: the two combs on P-384 in general registers ([Lean](../proofs/NistP/Models/P384Adx/Schedule.lean)) and the two routines in floating point ([$[k]G$](../proofs/NistP/Routines/Doubles/Base/Columns.lean), [$[k]P$](../proofs/NistP/Routines/Doubles/Times/Correct.lean)).
- Nine run the layout checker, each on its own layout. For the seven on P-521, the layout is [read off the code](../proofs/NistP/Models/Link/README.md). For the two on P-384 with IFMA, it is part of the model ([comb384](../proofs/NistP/Routines/Ifma384/CombProg.lean), [times384](../proofs/NistP/Routines/Ifma384/TimesSched.lean)).
- The three with six-bit windows on P-384 use the lemmas on [windows](../proofs/NistP/Scalar/WindowSchemes.lean).

The ten other methods for ECDH share three layouts and one argument, at the head of [windows.c](../code/small/c/windows.c) and proved as mathematics in [Room.window_sum](../proofs/NistP/SmallBase/Math/WindowSum.lean). A [test](../code/small/tests/program_test.c) checks the size condition and shows that, without the selection, SPLIT fails at its pair of scalars. The extent to which theorems cover the code of the other methods and layouts is stated in [SOUNDNESS.md](../SOUNDNESS.md#c-and-rust-implementations). In the calls, routines and other methods alike, every scalar in $[1,n-1]$ yields a finite point with a non-zero denominator, and [chapter 7](07-inversion.md) deals with the inversion of that denominator.

Apart from those that four of the routines use, the layout files describe combs and windows for further multipliers, vector widths and table sizes, and for batches with one scalar per lane. An [experiment](../bench/ablations/catalogue/README.md#layouts) runs the 39 files and the 26 layouts of the [separate catalogue](#the-layout-checker) as whole scalar multiplications on the bytecode interpreter. On the scalars tested, the results agree with plain arithmetic, except that a scalar fails exactly when it meets an excluded relation; all listed exceptional scalars and the named scalar of each near miss are among these. The experiment does not repair such scalars. The theorems on [paired windows](../proofs/NistP/Scalar/Merge.lean), [run-time combs](../proofs/NistP/Scalar/SplitPlans.lean) and [tables](../proofs/NistP/Scalar/TablePlans.lean) state such layouts in mathematical terms; the proofs of the routines do not rely on the last two.
