# 4. Variable-base multiplication

When $P$ is supplied at run time, a constant-time computation of $[k]P$ is dominated by approximately 380 doublings on P-384 and 516 on P-521, each depending on the one before. These doublings, with the additions interleaved among them, make up the *chain*. The doublings account for roughly two thirds of the call. The rest is spent on the additions and on the table of multiples of $P$ from which they read. This chapter gives three layouts of the computation. None of them spends an inversion on its tables in a single call.

- The [single-table windowed method](#single-table-windowed-method) keeps its table at a common denominator and runs the chain on the isomorphic curve where the entries are affine. It works well for code in which a multiplication costs the same wherever it occurs, as in general registers.
- Merged digits ([paired windows](#paired-windows) in the case of two digits) add table entries together in advance, in vector lanes and outside the chain. A single table on P-384 is 3 to 5% slower than four merged digits of four bits when the 52-bit multiply-add of AVX-512 (IFMA) runs in four lanes. Scalar code runs slower with paired windows.
- The [run-time comb](#run-time-comb) performs most of its doublings up front, in the [slope plane](02-doubling.md#the-slope-plane) of chapter 2, coordinates made of tangent slopes and differences of $x$-coordinates, where a doubling takes two rounds of four independent multiplications. In the same four lanes, merged digits are 9 to 11% slower than the comb on P-384. Paired windows on P-521 take less time than a comb on some cores with IFMA and more on others.

Which layout is best [depends on the core](#comparison-of-the-layouts), while the [widths of the digits](#choice-of-digit-widths) make only a small difference.

The *shared method* of our [C and Rust implementations](../code/small/README.md) and our [Go implementation](../go/README.md) is the simplest comb, with [one sign per base](#one-sign-per-base): six bases, one-bit digits and one table of 32 points. This comb has no exceptional scalar in $[1,n-1]$. The C and Rust implementations compute $[k]P$ with a [routine](../code/small/MACHINE.md#routines), a whole multiplication in assembly, on some cores, where it was measured to be quicker. Five routines have a single table, two have paired windows, and one is a comb with four bases. For comparison, ten [other methods](../code/small/C.md#other-methods-and-layouts) run the three layouts as bytecode ([table](#implementation)). To guard against a data-dependent prefetcher, ECDH keeps the peer's tables at a [random scale](#random-scale), a common denominator with a factor derived from 32 random bytes. This measure is supported by measurement only.

Callers that repeat work or run it in parallel stand to gain more. An ordinary ECDH in the C and Rust implementations takes 3.8 to 5.8 times as long as one with [stored tables](#stored-peer-tables) for the peer (thirteen processors). It takes 1.07 to 1.43 times as long as one result in a [batch of eight](#eight-way-batches) when IFMA is used on 512-bit registers (an experiment on four cores). [ECDH from the $x$-coordinate](#ecdh-from-the-x-coordinate) and ladders are given with their formulas and counts; no call uses them.

Three constructions involve no curve coefficient and are usable on other curves: [table entries computed on demand in lanes](#paired-windows), [the multiples $P$, $2P$ and $3P$](#tables-from-the-slope-plane) read from a single state of the slope plane (recovering their denominator needs $a\ne0$), and [two ladder steps](#alternatives) with more squarings. Lean proofs cover the recoding and the analysis of exceptional cases. The [last section](#proofs) gives their scope and their relation to the code.

Timings are for warm calls on Ice Lake unless a core is named ([timing conventions](01-problem.md#timing-settings)). Where a range spans three cores, they are Ice Lake, Granite Rapids and Zen 4. The mark [Lean](01-problem.md#notation-and-conventions) and the words for [where an idea runs](01-problem.md#implementations) are defined in chapter 1.

## Additions on and off the chain

Off the chain, an addition is considerably cheaper than on it. An addition on the chain has the accumulator, which carries a separate denominator, as one of its operands and requires between eleven and thirteen multiplications. Two table points, by contrast, can be added away from the critical path, in a batch whose results have a common denominator ([chapter 3](03-addition.md#levels-and-trees)), for about eight multiplications. Since the sums in a batch are independent, each can be placed in a lane of its own, and working in lanes also lowers the cost of each multiplication. A sum of two table points computed in lanes takes about 160 cycles on P-384 with IFMA in four lanes ([costs](arguments/shapes/prices.csv)). An addition to the accumulator takes 370 cycles in a separate loop and about 500 cycles between doublings, whereas on Granite Rapids and Zen 4 it takes about 370 cycles in both cases ([measurements](../bench/ablations/shapes/README.md#layouts-on-the-same-kernels)).

The three layouts move different numbers of additions off the chain. The single-table method adds a table entry after every six doublings, paired windows add once every ten doublings, and four merged digits of four bits add once every sixteen. The run-time comb performs most of its doublings without intervening additions. After those doublings the sums are computed in lanes, and a short chain finishes the computation.

<img src="../figures/04-shapes.png" width="540" alt="Three vertical timelines of one ECDH call on P-384 on Ice Lake, each drawn to the share of its cycles, with the width showing how many points are processed in parallel. Left, the single-table windowed method with mulx in one lane: one table made serially, then a grey chain of 378 doublings with 63 red rungs for additions, then the inversion and the final steps of the call. Middle, merged digits with IFMA in four lanes: 14 doublings in the slope plane, a block four lanes wide for four tables and 72 sums, then a chain of 368 doublings with 23 rungs. Right, the run-time comb with IFMA in four lanes: an orange bar of 290 doublings in the slope plane from which P, 2^96 P, 2^192 P and 2^288 P branch off into a block four lanes wide for four tables and 72 sums, then 92 doublings with 23 rungs. From left to right, the calls take 279, 130 and 119 thousand core cycles, and doublings are 64, 68 and 65 percent of these cycles.">

*Figure 4.1. The three layouts on P-384, with time flowing downwards: doublings in grey (orange in the [slope plane](#run-time-comb)), chain additions in red (63, 23 and 23), and tables and sums in blue. The left and right layouts are routines, and the middle one is an [experiment](#comparison-of-the-layouts) that merges four digits.*

The doublings themselves remain, and we know of no way to shorten or parallelize them. Neither curve has an efficient endomorphism. For both curves, $4p-t^2$ is squarefree, where $t$ denotes the trace of Frobenius ([factorizations](arguments/variable-base/out/facts.txt)). Hence Frobenius, which fixes every point of the group, generates the endomorphism ring, and any endomorphism other than multiplication by an integer has degree at least $(4p-t^2)/4$, comparable in size to $p$ (argued). A second chain does not avoid them either, since, starting at $2^{192}P$, it first needs 192 doublings.

## Signed odd digits

All three layouts write the scalar with odd digits. No digit is then zero, so that all digits are handled alike, and the incomplete addition formulas can be used, with care at the last addition. This is the regular recoding of Okeya and Takagi and of Joye and Tunstall, which the next two chapters use as well. Bos, Costello, Longa and Naehrig give a lucid account of it in section 4.1 of [2014/130](https://eprint.iacr.org/2014/130).

Rather than the bits 0 and 1, the recoding writes the scalar with signs $\pm1$, and this makes every digit odd. Any odd $K$ with $`{|K|}<2^L`$ can be written as a sum over $L$ bit positions:

```math
K=\sum_{i\lt L}e_i\,2^i,\qquad e_i=\begin{cases}+1&\text{if bit } i \text{ of } u \text{ is set}\\-1&\text{otherwise}\end{cases}\qquad u=\frac{K-1}{2}+2^{L-1}.
```

Since each sign equals twice a bit of $u$ minus one, the sum is $2u-(2^L-1)=K$. When $K$ is positive, $u$ is $K$ shifted down by one bit with the top bit set ([Lean](../proofs/NistP/Scalar/RecodeSigned.lean)). Because no carries arise, the string of signs can be partitioned arbitrarily: into windows, or into the columns of a comb. Here, as in chapters 5, 6 and 8, $L$ is a number of bit positions, but programs for points use it as chapter 2 does, for the numerator of the tangent slope.

<img src="../figures/04-recode.png" width="540" alt="The ten bits of 343, 0101010111, with arrows that move each bit down by one position; a 1 enters at bit position 9, so the top sign is plus, and the lowest bit is dropped. The signs at bit positions 9 to 0 are plus, minus, plus, minus, plus, minus, plus, minus, plus, plus. Cut into two five-bit windows they give 11 and minus 9, and 343 = 32 times 11 minus 9. Cut into two comb columns with teeth spacing 2 they give 341 and minus 339, and 343 = 2 times 341 minus 339.">

*Figure 4.2. The recoding of 343, partitioned into two windows and into two comb columns; each value is counted from the lowest bit position it covers.*

A digit is the sum over $w$ consecutive bit positions, counted from the lowest. When the $w$ bits of $u$ in those positions form the number $h$, the digit equals $d=2h-(2^w-1)$, an odd number with absolute value less than $2^w$ ([Lean](../proofs/NistP/Scalar/RecodeThm.lean)). The table contains $P,3P,\dots,(2^w-1)P$ and a masked negation applies the sign. The chain is Horner's rule: $w$ doublings, then one addition.

As the group order $n$ is odd, one of $k$ and $n-k$ is odd for $`0<k<n`$. Most routines use the odd one as $K$ and, where needed, negate the result or all digits under a mask; two of them work with the negative number $k-n$ when $k$ is even, which needs no negation. The choice can also be avoided. In the bytecode programs of the C and Rust implementations, one multiplication halves the scalar modulo $n$ to give $k'=k/2$, and the code then works with the odd number $K=2k'-n$, for which $u=k'+(2^L-1-n)/2$ minus a constant that accounts for the [start of the sum at $2P$](#one-sign-per-base) ([curve.c](../code/small/c/curve.c)). [Chapter 5](05-fixed-base.md#signed-combs) halves the point rather than the scalar.

The incomplete formulas fail on equal, opposite or infinite operands. In a chain of windows that are small relative to $n$, for odd $K$ with $`0<K<n`$, every step but the last is safe, and the last fails for at most one value of $K$ ([Lean](../proofs/NistP/Scalar/WindowOdd.lean)). With $K=2k'-n$ such values come as a pair $\pm K$. [Chapter 6](06-exceptions.md#the-odd-digit-lemma) contains the argument and its extension to combs and to [steps that add the accumulator twice](06-exceptions.md#steps-that-add-the-accumulator-twice), such as $(R+T)+R$ in place of $2R+T$.

<details><summary>Savings at the ends of windows and of the chain</summary>

Several of the fastest doublings and additions output their result negated; that spares a negation. Since the number of such steps is public, the sign changes are folded into the sign mask that the lookup applies in any case.

The tangent at the result of a window's last doubling is left out, because the addition provides the next one. The omission removes $D^2$ and $LN'$ from the [eight-multiplication doubling in tangent coordinates](02-doubling.md#tangent-coordinates) (Jacobian coordinates extended by the numerator $L$ of the tangent slope) and brings its cost from 4M + 4S down to 3M + 3S. Several routines write that doubling and the addition as one piece of code, to let their latencies overlap. The cost charged to an addition thus depends on where it is separated from its neighbours, and this accounts for the range of eleven to thirteen multiplications used in this chapter.

The digits should span the scalar with no bits to spare. On P-384, 64 six-bit digits achieve this, and the chain begins at the table entry of the top digit. On P-521, 87 six-bit digits cover 522 bits, and whichever of $k$ and $n-k$ is odd is used as it stands. Digits of four, five or ten bits cover 520 bit positions, one fewer than P-521 has. There are three ways to place the last bit position without adding a digit.

- [Shorten the scalar](06-exceptions.md#shortening-the-scalar) to 520 bit positions. This needs one extra addition, a subtraction of $P$ that is always computed and is selected by a mask, with every sum held below $n$ ([Lean](../proofs/NistP/Scalar/WindowSchemes.lean)). The [routine with AVX2](../code/small/gen/times521.go) does this. A run-time comb can make the correction with another fixed multiple of $P$.
- Split off the lowest sign $t$, so that $K=t+2K'$ with 520 signs in $K'$, and end the chain with a doubling and the addition of $tP$. No scalar is exceptional, and no selection is made. The [routine with IFMA](../code/small/gen/paired521.go) ends this way ([argument](06-exceptions.md#ending-with-a-shorter-window), [Lean](../proofs/NistP/Routines/Ifma521/Times0Top.lean)).
- Recode whichever of $k$ and $n-k$ is odd with a top digit of 1 at $2^{520}$, and substitute $n+18$ for the exceptional value $n-18$, a change that negates the result ([Lean](../proofs/NistP/Scalar/SplitMul.lean); ten-bit digits, count only).

</details>

## Single-table windowed method

An addition on the chain is quickest when the table entry is affine, and the entries can be treated as affine without an inversion. In scalar code, $[k]P$ takes 1.5 to 3% longer if the table is made affine by an inversion, on both curves and the three cores ([ratios](../bench/results/ratios.txt)). Fay ([2014/1014](https://eprint.iacr.org/2014/1014)) described the method, which runs the chain relative to the table's denominator. Dettman implemented it on P-521 and in libsecp256k1 ([pull request 171](https://github.com/bitcoin-core/secp256k1/pull/171), 2014).

All entries are brought to a common denominator $F$: an entry $(x,y)$ is held at scale $F$ as the pair $(xF^2,yF^3)$. These pairs are affine points on the isomorphic curve $y^2=x^3-3F^4x+bF^6$ ([chapter 3](03-addition.md#scales-and-isomorphic-curves)), and it is on that curve that the chain runs. At the end, $F$ is multiplied into the denominator $Z$ of the chain, and the call's sole inversion, needed regardless, clears both.

All that changes for the chain is the coefficient $a$, which becomes $-3F^4$. Additions never touch the coefficients, and when $a=0$, as in libsecp256k1, no change at all is needed. Because the standard doubling involves $a$ in every step, it needs a ninth multiplication, or it carries one more value and updates it after each addition: $aZ^4$, following Fay, or $F^2Z^2$, which preserves the shortcut for $a={-3}$ in [eight multiplications](../formulas/catalogue/doubling/dbl-zz-5m3s.formula).

The change of curve leaves [tangent coordinates](02-doubling.md#tangent-coordinates) as they are. Their state is $(X,N,Z,L)$, where $N=2Y$ and $L$ is the numerator of the tangent slope, and each step updates $L$ without reference to the coefficient. Hence the chain uses $a$ in only one place, the first tangent ([Lean](../proofs/NistP/Models/P384Adx/Mul.lean) for six-bit windows on P-384, on field elements):

```
start     (X, N) = entry of the top digit,  Z = 1,  L = 3(X − F²)(X + F²)
window    w doublings, one mixed addition that updates L
end       Z ← Z·F,  one inversion
```

The formulas make no use of $b$ either, in any of the three layouts. A pair $(x,y)$ that is not on the curve would consequently be multiplied on a different curve, perhaps a weak one. Hence the input is [validated first](13-constant-time.md#point-validation).

Windows are six bits wide. When no inversion is made, the 32 multiples $P,\dots,63P$ are computed in some 215 multiplications ([chapter 3](03-addition.md#tables-of-odd-multiples)). With the table at that cost, six bits are slightly better than the neighbouring widths. Five-bit windows make $[k]P$ 1.3 to 2.5% slower in scalar experiments built to the same design ([method](../bench/ablations/scalar/README.md), [measurements](../bench/ablations/results/ice-lake/scalar.csv)), and in a [cost model](#choice-of-digit-widths) seven-bit windows are slower than six-bit ones.

The [routine for P-384 in general registers of x86-64](../code/small/gen/times384x.go) runs 63 windows of 33M + 26S each (five doublings at 4M + 4S each, one doubling at 3M + 3S and one addition at 10M + 3S), and building its table from a point in Jacobian coordinates costs another 217 multiplications. Including entry and exit (the test that $P$ is on the curve, the two ends of the chain and the conversion to affine coordinates) but not the inversion, the total is 10.3 multiplications per bit. [Its counterpart for P-521](../code/small/gen/times521x.go) runs 86 windows of 54 multiplications each (seven per doubling, and twelve for the addition, which also covers leaving and re-entering the sequence of doublings), and building its table costs another 221 multiplications. Per bit, that is 9.4 multiplications ([counts](arguments/variable-base/out/facts.txt)).

A constant-time lookup touches every entry, but with every digit known at the start, many lookups can share one table scan. With byte shuffles, four scans of a transposed table are enough for 64 digits ([chapter 5](05-fixed-base.md#batched-table-scans)), and the chain then loads its points from public addresses. Four of the five routines read their table in this way, sixteen digits at a time. The routine for P-521 on x86-64 instead permutes 32-bit words between windows, eight digits at a time. All lookups together need under 1% of the time of the routine for P-384 on x86-64, and under 2% of the time of the single-table call of Figure 4.5 ([measurements](../bench/ablations/results/ice-lake/shapes.csv), rows `phases`). On P-384 in general registers, the selected points take 6 KiB of stack.

## Paired windows

Wider windows would take more additions off the chain, but a ten-bit window needs a table of 512 points, and one call on P-384 reads only 38 of them. We compute exactly those 38, each as the sum of two entries of small tables. The same works with more than two digits per window, which we call merged digits.

Every odd ten-bit digit can be written as $32d'+d$ with odd five-bit digits $d'$ and $d$ ([Lean](../proofs/NistP/Scalar/RecodeThm.lean)). We store two tables of 16 points, the odd multiples of $P$ and of $32P$, select one point from each, and add the two. There are 38 such sums on P-384 and 52 on P-521, none of which depends on another or on the chain. The chain adds once every ten doublings, half as often as with five-bit windows.

<img src="../figures/04-merged.png" width="540" alt="Top: the leading 44 bits of a P-384 scalar as filled and empty squares, bracketed into windows of ten, with one short window of four; in each window the upper five bits are blue and the lower five green; one window reads d′ = 11, d = −9. Middle: a grid of 32 by 32 small dots, columns d′ times 32P and rows d times P for odd d′ and d from −31 to 31; the sixteen positive entries of each axis are filled, the negative ones are open. 38 large dots mark the sums this scalar needs; the one at d′ = 11, d = −9 is 343P. Below, the 38 sums fill five rows of eight lanes, computed in parallel with a common denominator and no inversion. Bottom: forty bits of the chain with five-bit windows, an addition every five doublings, 76 in all, and the shorter chain with paired windows, one addition every ten, 38 in all.">

*Figure 4.3. Paired windows on P-384. The grid is the ten-bit table, and only its 38 marked entries are computed. Open marks on the axes denote negated table entries. The routines on P-521 compute their sums four at a time.*

The sums are computed in one batch, as one wide level of a tree ([chapter 3](03-addition.md#levels-and-trees)). A sum costs 7M + 1S, and the scale of every sum grows by one common factor $Q$, the product of their differences of $x$-coordinates. So the entries are built in lanes without any inversion, and the chain stays on the isomorphic curve as before. One zero difference would invalidate the batch, but none occurs, because $32d'\pm d$ is odd and far smaller than $n$ ([Lean](../proofs/NistP/Scalar/Merge.lean)). Lanes without a window, like two of the forty lanes in Figure 4.3, have to be kept out of $Q$ or hold a pair whose difference is not zero.

Pairing brings no reduction in the number of multiplications. On P-521, counting seven multiplications per doubling, eleven per addition and the idle lanes, paired windows (with the tables and sums of the routine with AVX2) and a single six-bit table each need about 4,800 multiplications ([count](arguments/comb-counts/out/counts.txt)). Instead, pairing shifts a seventh of the multiplications into lanes and takes 34 additions off the chain. That helps if a multiplication in lanes is clearly cheaper than one on the chain.

So the gain depends on the lanes. For IFMA in four lanes, ECDH on P-384 is 3 to 5% slower with a single six-bit table than with four merged digits of four bits ([below](#comparison-of-the-layouts)), and in a [cost model](#choice-of-digit-widths) these four digits cost up to 2% less than two digits of five bits. Pairing, by contrast, slows scalar code by 3 to 5% ([measurements](../bench/ablations/results/ice-lake/scalar.csv), three cores). Scalar code can also invert $Q$; a sum then costs 5M + 1S, without the scaling by $Q^2$ and $Q^3$, and in these measurements the saving and the cost of the inversion are equal to within 1% of the call.

Paired windows bring together two old ideas: Straus's joint table for two digits, and the practice in addition chains of computing only the entries that will be used. Aardal and Aranha ([2022/748](https://eprint.iacr.org/2022/748)) build a joint table for a point and its image under an endomorphism. Entries computed on demand in addition chains appear in [Bernstein 2002](https://cr.yp.to/papers/pippenger-20020118-retypeset20220327.pdf), section 3, and in [Bos and Coster 1989](https://ir.cwi.nl/pub/5809/5809D.pdf), section 5. Lim and Hwang (ICISC 1999, as presented in [Hankerson, Menezes, Vanstone](https://doi.org/10.1007/b97644), Note 3.46) take this approach for a fixed-base comb with one actual inversion.

<details><summary>Building and scaling the tables; operation counts</summary>

In the [routine for P-521 with IFMA](../code/small/gen/paired521.go), the first ten doublings give $1,4,8,16,32$ times $P$ and the same multiples of $32P$, and these are brought to one denominator. The first level computes $3,5=4\mp1$ and $7=8-1$, and the second level computes $16\pm j$ and $32-j$ for $j=1,3,5,7$, where the two points $16\pm j$ share one difference of $x$-coordinates. The sums for the windows come in the third. The [routine with AVX2](../code/small/gen/windows521.go) stops after nine doublings and, in the table of $32P$, forms $24+j$ from $24=16+8$ instead of $32-j$; its doublings, tables and sums cost 148 multiplications and 25 squarings, four lanes wide ([count](arguments/comb-counts/out/counts.txt)). A third plan starts from six doublings and, within each table, reaches the centre 24 by doubling 3 ([Lean](../proofs/NistP/Scalar/TablePlans.lean) for the three plans).

Since the 38 sums on P-384 (52 on P-521) draw on only 32 points, rescaling the tables is cheaper than rescaling the selected points. Let $A_i$ and $B_i$ be the two points of window $i$, at scale $F$ ([formula](../formulas/catalogue/common/merged-digits-4-windows.formula) for four windows, with the sums negated):

```
hᵢ = x(Aᵢ) − x(Bᵢ)        Q = ∏ hᵢ        lᵢ = Q/hᵢ   (the product of the other h)
uᵢ = (y(Aᵢ) − y(Bᵢ))·lᵢ
Xᵢ = uᵢ² − Q²·x(Aᵢ) − Q²·x(Bᵢ)
Yᵢ = uᵢ·(Q²·x(Bᵢ) − Xᵢ) − Q³·y(Bᵢ)                at scale F·Q
```

Selecting the points once yields $Q$ and the $u_i$. All 32 $x$-coordinates of the tables are then multiplied by $Q^2$, and the 16 $y$-coordinates of the table of the $B_i$ by $Q^3$, after which the points are selected a second time. Leaving $l_i$ aside, a sum now costs 2M + 1S, where a sum in the level of chapter 3 costs 4M + 1S. For 48 multiplications of scaling, 76 are saved on P-384 and 104 on P-521. The [routine with AVX2](../code/small/gen/windows521.go) scales this way; the routine with IFMA and the other methods with paired windows scale each sum.

The ten doublings of $P$ that begin the tables are not extra, because the chain begins ten bits lower, from the point of the top window. For P-384, the chain in the layout of Figure 4.3 begins with bits 374 to 383, then processes one window of four bits and 37 windows of ten bits ([Lean](../proofs/NistP/Scalar/SplitMul.lean); an [experiment](../bench/ablations/catalogue/README.md) runs this layout from its [layout file](06-exceptions.md#layout-files)). In all there are $10+374$ doublings (a six-bit table takes 5 and its chain 378) and 38 additions. P-521 has 52 windows, and its chain has 510 doublings and 51 additions, followed by the subtraction of $P$ or by the doubling and addition for the lowest sign; for a top digit at $2^{520}$, the chain instead begins by adding the point of the top window to $1024P$. The other methods with paired windows use only ten-bit windows, 39 of them on P-384 and 53 on P-521 ([windows.c](../code/small/c/windows.c)).

</details>

## Run-time comb

The third layout reduces the cost of most doublings. In code that carries out four multiplications together, cost is measured in rounds. A doubling on the chain needs two and a half or three rounds, compared with two for a doubling in the [slope plane](02-doubling.md#the-slope-plane) from chapter 2. Since we are aware of no addition in that representation, and entering or leaving it costs around a dozen multiplications, it is best reserved for one long, unbroken run of doublings. The comb reorders the work so that such a run appears.

For P-384, the scalar is split into four 96-bit parts, with part $j$ multiplying the base $P_j=2^{96j}P$. The bases are determined by $P$ alone, and one run of 288 consecutive doublings in the slope plane passes through them all. The four short multiplications left over are computed on a common short chain. The result is a comb like the one for a fixed base ([chapter 5](05-fixed-base.md)), but with tables computed at run time. Every part has 24 four-bit digits, and column $c$ is made up of digit $c$ from each part. Writing $d_0,\dots,d_{95}$ for the four-bit digits of $K$,

```math
S_c=\sum_{j<4} d_{24j+c}\,P_j,\qquad [K]P=\sum_{c<24}16^c\,S_c .
```

Each lane builds the table of one base. A two-level tree forms all 24 column sums together, away from the critical path, and the sums remain at their common scale and need no inversion. The short chain applies Horner's rule to the columns and consists of 92 doublings and 23 additions. This is the layout of the [routine for P-384 with IFMA](../code/small/gen/split384.go).

<img src="../figures/04-split.png" width="540" alt="An orange vertical line, 288 doublings in the slope plane, with stops at P, 2^96 P, 2^192 P and 2^288 P, each with one table per base. Each stop has a row of 24 cells, the four-bit signed digits of its part of the scalar. One column of four cells is marked blue and leads down to its sum S_c in a row of 24 column sums, computed with 72 additions in parallel across lanes. Below, a grey chain takes the sums from left to right, with 92 doublings and 23 additions, and ends in [k]P.">

*Figure 4.4. The run-time comb for P-384 with four bases. The figure leaves out the construction of the tables and the two extra doublings in the slope plane that the comb uses.*

The count of doublings stays almost the same, yet three quarters of them (seven eighths with eight bases) are now done in the slope plane. In test kernels for P-384 that use IFMA on 256-bit registers, a doubling on the chain takes 1.15 to 1.17 times as long as one in the slope plane ([chapter 2](02-doubling.md#comparison-and-measurements)). Measurements of the effect on the call follow [below](#comparison-of-the-layouts).

In the four-base comb for P-384, no sum in the tree is exceptional ([Lean](../proofs/NistP/Scalar/SplitThm.lean)). For one value of $K$, the last addition of the chain has equal operands, and the result is then twice either of them ([Lean](../proofs/NistP/Scalar/SplitMul.lean)). The routine always computes that doubling and [selects the result](06-exceptions.md#selecting-the-result) by a mask, so the sequence of operations does not depend on the scalar. The [other method](#implementation) SPLIT does the same, on both curves.

The reordering draws on two earlier methods. Pippenger (1976; presented in [Bernstein 2002](https://cr.yp.to/papers/pippenger-20020118-retypeset20220327.pdf), section 7) constructs a comb at run time. Schroeppel and Beaver ([SAND2003-4282](https://www.osti.gov/biblio/918256), section 6) carry out every doubling first, after which the additions of each level share an inversion.

### Tables from the slope plane

Digits of four bits require the odd multiples of each base up to 15, and these can be computed straight from states of the slope plane. Each state describes a point $P$ along with $2P$ and $4P$, and with them the chord through the first two. [Six multiplications](../formulas/catalogue/doubling/plane-multiples-5m1s.formula) turn one state into $P$, $2P$ and $3P$ over a shared denominator. Two doublings later, the state supplies $4P$ and $12P$ in the same way.

The table is completed by the sums $4+1$, $4+3$, $12\pm1$ and $12\pm3$, for [67 multiplications](../formulas/catalogue/doubling/plane-odd-multiples-15.formula) in each lane, including the factor that brings all lanes to one scale (Lean, for the [table](../proofs/NistP/Formulas/DoublingRuns.lean) and the [count](../proofs/NistP/Formulas/Costs.lean)). Leaving the plane first and then building the table with [the best table construction from a point](../formulas/catalogue/common/table-8-chain.formula) takes 77 without that factor ([count](arguments/variable-base/out/facts.txt)). The routine with IFMA [builds its tables](../code/small/gen/columns384.go) from states using the same sums. For five-bit digits, a state three doublings after the first [gives](../formulas/catalogue/doubling/plane-multiples-4p-7m1s.formula) $8P$, $16P$, $24P$ and $32P$; fourteen of the sums $8c\pm1$ and $8c\pm3$ for $c=1$ to $4$, computed over eight differences of $x$-coordinates, complete the table to 31 in one level (count only).

<details><summary>Multiples of a point from a state of the slope plane</summary>

The state $(\sigma,t,e)$ and the value $\eta$ are as defined in [chapter 2](02-doubling.md#recovering-the-scale). Suppose $(\sigma,t,e)$ carries the common factor $\kappa$, its scale, where $\kappa^3=\eta^3\sigma$, and write $P_0$ for the first of its three points.

```
w = e + t      l = t + w + σ      q = 12·t·(w + σ)             all over Z = 6κ
 P₀ = ( 3(l² + 4σt),       9σq   )
2P₀ = ( 3(l² − 8σt),       108σt² )
3P₀ = ( 3(l² + 4σt − q),   9qe   )
Z³ = 216·η³·σ        Z⁴ = X(P₀)² − 2·l·Y(P₀)      (a = −3)
```

Obtaining $Z$ alone would require a division. However, $(XZ^6,YZ^9,Z^4)$ already represents the same point in Jacobian coordinates ([Lean](../proofs/NistP/Formulas/Doubling/PlaneExitPoint9m4s.lean)). Each doubling scales $\kappa$ by $e(\sigma e-w^2)$ ([Lean](../proofs/NistP/Formulas/Doubling/PlaneDbl4m4s.lean)), and multiplying by this factor puts two states over a common denominator. The formulas are in the files [three multiples](../formulas/catalogue/doubling/plane-multiples-5m1s.formula) ([Lean](../proofs/NistP/Formulas/Doubling/PlaneMultiples5m1s.lean)) and [the table to 15](../formulas/catalogue/doubling/plane-odd-multiples-15.formula). If some intermediate values of the doublings are kept as well, the table takes 56 multiplications ([the four points](../formulas/catalogue/doubling/plane-read-four-15m3s.formula), [the six sums](../formulas/catalogue/doubling/six-sums-ratio-31m7s.formula)). No routine keeps these intermediate values. The two formulas run as [test kernels](../bench/ablations/catalogue/README.md).

For Tate's normal form, multiples of this kind are classical ([Sutherland](https://arxiv.org/abs/0811.0296), section 2).

</details>

### Parameters

Adding bases makes the final chain shorter, at the price of more tables and more levels. Below are parameters for P-384.

| bases | digit | columns | doublings in the slope plane | final chain: doublings, additions | runs in |
|---|---|---|---|---|---|
| 4 | 4 bits | 24 | 290 | 92, 23 | routine [with IFMA](../code/small/gen/split384.go); the same digits in the other methods SPLIT and ROUNDS |
| 8 | 4 bits | 12 | 338 | 44, 11 | the same digits in an [experiment](../bench/ablations/catalogue/README.md) on a [layout file](06-exceptions.md#layout-files) ([Lean](../proofs/NistP/Scalar/SplitMul.lean); one value of $K$ is exceptional, as with four bases) |
| 8 | 2 bits | 24 | 336 | 46, 23 | routine [in floating point](../code/small/gen/open384.go), on public data |
| 6 | 1 bit | 64 | 320 | 64 steps $2R+T$ | [main calls](#one-sign-per-base) |

When the table draws on later states, as it does for $4P$ and $12P$, the doublings in the slope plane go on for two steps beyond the last base, or for three steps with five-bit digits. The columns need not share a scale. Each column can keep a separate denominator, and the addition rescales the accumulator to that denominator ([formula](../formulas/catalogue/lanes/win16-full-13r4.formula) for four-bit digits).

The routine in floating point, which serves [verification on Zen 2 and Zen 3](../code/small/MACHINE.md#verification-in-floating-point), keeps such denominators. It gives each lane two neighbouring bases and tabulates their eight sums $`dP_j+d'P_{j+1}`$ up to sign. A column then again holds four points, and the two doublings and the addition are done by [one step](06-exceptions.md#removing-the-exceptional-scalar) $(2R+S_c)+2R$ ([formula](../formulas/catalogue/lanes/win4-full-8r4-twice.formula)), which leaves no exceptional scalar ([Lean](../proofs/NistP/Scalar/SplitPlans.lean)). The same Lean file checks two layouts for the [shortened scalar](06-exceptions.md#shortening-the-scalar) of P-521: four bases with five-bit digits, and eight with four-bit digits.

## Comparison of the layouts

Among the layouts built on the same kernels for P-384 with IFMA in four lanes, the run-time comb is the quickest, and on the three cores no two of these layouts are more than 16% apart (Figure 4.5). In our measurements the slope plane wins where rounds of four multiplications are the best way to fill the registers.

An [experiment](../bench/ablations/shapes/README.md) derives the layouts of the figure from the routine with IFMA and times ECDH with each layout: one six-bit table, four merged digits of four bits, the run-time comb with four bases, and a comb with two bases, which performs 198 doublings in the slope plane. All of them call the same doublings, addition and multiplications in lanes, and are framed by the same entry, final [division](07-inversion.md#division) and exit ([measurements](../bench/ablations/results/ice-lake/shapes.csv)); that sharing is what lets differences of a few percent be measured. The single table has its own program and scan, which take up about 6% of its call. The last bar shows the [shared method](#one-sign-per-base), on other kernels.

<img src="../figures/04-three.png" width="540" alt="Horizontal bars of thousand core cycles for one ECDH call on P-384 with IFMA in four lanes, Ice Lake, warm, split by phase into four parts: grey for chain doublings, inversion and the rest; orange for slope-plane doublings; red for chain additions and steps 2R + T; blue for tables, sums and lookups. Beside each bar is the time relative to the comb with four bases on Ice Lake, Granite Rapids and Zen 4. On the same kernels: single table 136, +12, +14, +16 percent; merged digits 130, +9, +10, +11; 2-base comb 123, +3, +3, +4; 4-base comb 119, the base. Shared method: 6-base comb 119, −2, +7, +2. The single table takes 3 to 5 percent longer than merged digits, and merged digits take 9 to 11 percent longer than the comb with four bases.">

*Figure 4.5. Cycles for ECDH on P-384 with each layout on Ice Lake, and time relative to the comb with four bases on three cores.*

Merging digits cuts the additions on the chain. The growth of the tables and sums offsets about half of that saving or more, so a single table takes only 3 to 5% longer. The run-time comb does not change the additions, tables and sums but transfers doublings from the chain into the slope plane, and merged digits are 9 to 11% slower than the comb. Part of that gap comes from these kernels, in which a doubling on the chain takes 1.20 to 1.24 times as long as one in the plane, a larger ratio than in the test kernels [above](#run-time-comb).

The shared method differs from four bases by at most 2.5% on Ice Lake and Zen 4, and also on Granite Rapids when the [fences](../code/small/MACHINE.md#settings-by-core) that [pace its multiplications](11-machine.md#staying-below-the-threshold) are turned off. It takes 13% longer on Sapphire Rapids, where the routine is chosen.

The alternative to rounds of four is to spread the limbs of one multiplication over the lanes ([chapter 10](10-field-vector.md#one-element-across-lanes)). When that fills the registers well, it is [competitive with the plane](02-doubling.md#comparison-and-measurements). The chains of Figure 4.5 on the same kernels double this way, and the routine for P-521 with IFMA also doubles this way, in seven multiplications between its paired windows.

The table compares this routine and three others for x86-64 with the shared method. An entry is the time of ECDH with the shared method divided by the time of ECDH with the routine, both in the same [backend](../code/small/MACHINE.md#backends), whether or not the backend and the routine are chosen on that core ([measurements](../bench/ablations/results/ice-lake/shapes.csv), rows `designs`; avx2 on AMD's cores only). Each entry compares two designs, which differ in representation and formulas as well as in layout.

| routine | Ice Lake | Sapphire Rapids | Granite Rapids | Zen 4 | Zen 5 |
|---|--:|--:|--:|--:|--:|
| P-521, paired windows, ifma | 0.96 | 1.18 | 1.08 | 1.03 | 0.72 |
| P-521, paired windows, avx2 | | | | 1.35 | 1.35 |
| P-384, single table, mulx | 1.18 | 1.19 | 1.20 | 1.21 | 1.29 |
| P-521, single table, mulx | 1.15 | 1.10 | 1.11 | 1.15 | 1.11 |

Paired windows are chosen for P-521 with IFMA on Sapphire, Emerald and Granite Rapids. With IFMA the shared method performs best on Zen 5, where it doubles and joins columns in 512-bit registers while the routines work in 256 bits. On that core, four bases on P-384 also take 1.29 times as long as six. The effect of the plane inside the comb of the shared method is timed in [chapter 2](02-doubling.md#whole-calls-of-the-c-implementation).

The [other methods](../code/small/C.md#other-methods-and-layouts) run the layouts on every backend. In their chains each sum and each multiplication is executed as its own bytecode instruction, whereas a run of doublings in the slope plane is one instruction. For this reason their timings favour the comb and overstate the gaps. In the backends ifma and avx2, the best method with paired windows is faster than the best method with one table. In the other backends the single table is faster, except in mulx on P-521, where the times of the two differ by at most 2% ([measurements](../bench/results/methods.txt), Emerald Rapids and Neoverse V2).

Rounds per bit give a scale for these results. On the three cores, a call of the routine for P-384 with IFMA takes the time of 2.9 to 3.1 rounds of the slope plane per bit. This figure is the call's time, excluding the inversion, entry and exit, divided by 384 and by half the duration of a doubling in the plane ([measurements](../bench/ablations/results/ice-lake/shapes.csv), rows `phases` and `steps`). A count of operations gives about 2.9 rounds per bit for one chain of six-bit windows in four lanes ([seventeen rounds per window](../formulas/catalogue/lanes/win64-sub-17r4-twice.formula), the fewest known to us, plus 53 or more for the table; [count](arguments/variable-base/out/facts.txt)), but that chain also does more work between its rounds.

## Choice of digit widths

Varying the widths, or the number of merged digits, changes little. Without the run-time comb, the choice of digits affects only 19 to 25% of a call on five cores (the three cores, Sapphire Rapids and Zen 5). Near the optimum, each addition removed from the chain is offset by larger tables and more sums.

Using [costs derived](../bench/ablations/shapes/prices.py) from the timed P-384 calls, a [cost model](arguments/shapes/chain_shapes.py) ranks 55 partitions of a window into one to four merged digits of 3 to 8 bits. At the costs of these five cores, no partition is more than 0.1% cheaper than the merged digits of Figure 4.5, and 13 to 22 partitions cost at most 2% more than the best. Across 2,000 draws that perturb every cost by up to 15%, the best partition gains 0.9% or less in 95% of the draws ([Ice Lake](arguments/shapes/out/chain_shapes.txt), [the other cores](arguments/shapes/out/cores.txt)). The model's own error can be larger. On the three cores the model predicts that a single six-bit table is slower by 7.5%, 3.3% and 5.2%, whereas the timings in cycles give 4.9%, 3.4% and 4.6%.

## One sign per base

The shared method of the C, Rust and Go implementations adopts the run-time comb in its simplest form, so that $[k]P$ runs on the comb code that $[k]G$ needs anyway ([comb.c](../code/small/c/comb.c), [comb.go](../go/comb.go)). All backends, with or without vector multipliers, share one layout. No valid scalar is exceptional, and an ECDH by the bytecode programs of the C and Rust implementations costs 10.5 multiplications per bit on P-384 and 10.3 on P-521, excluding the inversion.

Six bases $P_v=2^{cv}P$ all come from the same sequence of doublings in the slope plane, spaced $c=64$ apart on P-384 and $c=87$ on P-521. As in chapters 5 and 6, $c$ is also the number of columns here, and $j$ indexes the columns. Since digits are one bit wide, each column has the form $\pm P_0\pm\dots\pm P_5$, and one table of the 32 sums $P_5\pm P_4\pm\dots\pm P_0$ covers every column up to sign.

A [conversion out of the slope plane](02-doubling.md#entry-exit-and-overhead) yields each base over a denominator of its own, and [cofactors](03-addition.md#levels-and-trees) bring them over a common one. Three levels of [sums and differences](03-addition.md#implementation) then build the table from them. The C and Rust implementations use the first two levels for the four points $U=P_5\pm P_4\pm P_3$ and the four points $V=P_2\pm P_1\pm P_0$, and the third for all $U\pm V$. No inversion is spent on the table, which remains at its scale.

Each column $T_j$ is fetched with a single table lookup. The chain is a sequence of $c$ *column steps* $R\leftarrow2R+T_j$, taken from the top column downward. Each step is the [double-and-add through a parabola](03-addition.md#addition-through-a-parabola), which needs 17 multiplications in five rounds of up to four ([`step-5r4`](../formulas/catalogue/lanes/step-5r4.formula)). It can also be arranged in six rounds of up to three multiplications, with the same 17 multiplications in the backend sve ([svestep.go](../code/small/gen/svestep.go)) and in neon on P-384, and with 18 multiplications in the neon and sve2 backends of the Go implementation ([`step-6r3`](../formulas/catalogue/lanes/step-6r3.formula)).

The step fails when $R=T_j$ or $2R+T_j=O$, but it gives the correct result when $T_j={-R}$. A chain started at the top column can meet the first case: on P-384 its first step does so for [one scalar in 64](arguments/small-comb/out/steps.txt), when the two top columns carry the same six signs. For this reason the chain begins at $R=2P$. This point, the *start*, is read off the slope plane after the first doubling and is kept with the table. Its contribution $2^{c+1}$ is subtracted from the scalar in advance; with $L=6c$ bit positions and $K=2k'-n$ for the [halved scalar](#signed-odd-digits) $k'$,

```math
K=2^{c+1}+\sum_{j\lt c}2^j\sum_{v\lt6}e_{cv+j}\,2^{cv},\qquad u=k'+\frac{2^L-1-n}{2}-2^c .
```

With this start no step is exceptional for any scalar $`0<k<n`$ ([chapter 6](06-exceptions.md#starting-from-2p)). Hopwood's [double-and-add with digits $\pm1$](https://github.com/zcash/zcash/issues/3924) shares this start at $2P$.

At the level of field elements two theorems cover the method. By `onceComb_spec` ([Lean](../proofs/NistP/SmallBase/Math/Plan.lean); [`seen_spec`](../proofs/NistP/GoSmall/Math/Comb.lean) for the table as Go builds it) the table and the start are correct for every point $P\ne O$ of the curve, and by `rows_secret` ([Lean](../proofs/NistP/SmallBase/Math/Rows.lean)) no addition fails and the result is $[2k']P$ for $`0<k'<n`$.

### Cost

In the bytecode programs, an ECDH on P-384 needs 4,050 multiplications, not counting the inversion. The 320 doublings account for 2,560 of them, the exit from the plane and the table for 387, the 64 steps for 1,088, and entry and end for 15. P-521 needs 5,361 ([counts](arguments/small-comb/out/counts.txt)). A [single-table windowed method](#single-table-windowed-method) needs fewer. Nine out of ten of the comb's multiplications, however, sit in two short loops whose rounds are full or close to full. With the remainder packed four to a round, and additions and table lookups ignored, the operation count comes to 2.7 to 2.8 rounds per bit.

Five and six bases differ by no more than 1% in multiplications, while seven need 3 to 5% more because their table doubles. Eight bases in two tables of eight points, with the step $(R+A)+(R+B)$ of [doubling as two sums](03-addition.md#doubling-as-two-sums), need [no start](06-exceptions.md#steps-that-add-the-accumulator-twice) and no formula on the chain but the sum; at 27 multiplications a step they cost 5 to 7% more than six.

### Random scale

A peer who picks $P$ knows the words of the tables derived from it, and can make one of them look like an address. Once the secret key has selected such a word, the data-dependent prefetcher of Apple's M2 follows it ([chapter 13](13-constant-time.md#data-dependent-prefetchers)). For this reason, the ECDH of the C, Rust and Go implementations moves the table onto an isomorphic curve chosen by a random seed, which the peer must not be able to predict. The effect on the prefetcher is supported by measurement only, without a proof. An $x$-coordinate of zero, which the peer can induce, stays zero at any scale.

The [random isomorphisms](https://doi.org/10.1007/3-540-44709-1_31) of Joye and Tymen, a neat defence against power analysis, work here too, because any non-zero factor can go into the denominator. The factor is derived from a 32-byte random seed. In the C and Rust implementations, ECDH receives the seed from the caller, and the seed must be fresh for every call and independent of the key; the Go implementation generates the seed internally. Let $\rho$ be $2^{256}$ plus the seed. It joins the common denominator of the bases as the denominator of one more point, which costs [seven multiplications](arguments/small-comb/out/counts.txt), and every later level inherits it. The two theorems [above](#one-sign-per-base) hold for any seed and say of the scale only that it is non-zero. A routine instead receives the point in Jacobian coordinates with $Z=\rho$, at a cost of four multiplications, and its tables inherit that denominator.

## Stored peer tables

When the same public $P$ recurs across calls, the work that depends only on $P$ can be stored. ECDH then runs on the same comb as key generation by the bytecode programs, and at about its speed. In the C and Rust implementations, a call without stored tables takes 3.8 to 5.8 times as long as a call on stored tables (3.7 to 6.5 times as long in the Go implementation), as measured with warm calls on thirteen processors ([benchmark results](../bench/results/small.csv)). Preparing the tables takes as long as 2.5 to 8.5 ordinary calls in the C implementation (5 to 14 in the Go implementation).

The C implementation provides [`fastp_prepare_peer`](../code/small/c/fastp.h), and the Rust implementation provides `prepare_peer`. Each writes, into storage of 81 KiB, the same comb for $P$ that the bytecode programs hold for $G$ under secret scalars. The Go implementation provides [`NewPeer`](../go/ecdh.go). The entries are kept at the scale $\rho$ derived from a seed, and in the C and Rust implementations this adds four multiplications to each call. The seed, or the scale derived from it, is stored together with the tables, so the tables must be kept private, and like the key they must be protected from change.

A lighter form, which no call has, would store only the values of the slope plane from which the run-time comb builds its tables: 1.3 to 5.2 KiB ([count](arguments/comb-counts/out/counts.txt)). The initial doublings depend only on $P$. On P-384 they are 2,560 of the [4,050 multiplications](#cost) of the shared method, and they take 46 to 50% of the time of ECDH computed by the routine with IFMA ([measurements](../bench/ablations/results/ice-lake/shapes.csv), rows `phases`). Because the stored values match those the call would compute from $P$, the remaining computation and its analysis of exceptional cases would be left as they are.

## ECDH from the x-coordinate

Given a compressed key, ECDH need not compute the square root that recovers $y$, provided that it rejects twist points. A compressed key supplies $x$; recovering $y$ requires a square root of $f=x^3-3x+b$, computed by a chain of 381 squarings and 13 multiplications on P-384, and of 519 squarings on P-521 ([Lean](../proofs/NistP/Field/Chain.lean)). ECDH returns nothing but an $x$-coordinate, and Dettman showed that a windowed chain can do without $y$ ([CFRG list](https://mailarchive.ietf.org/arch/msg/cfrg/7DyYY6gg32wDgHAhgSb6XxMDlJA/), January 2015). No call uses the method below or its way of validating the input. [A script](arguments/variable-base/facts.py) runs it with six-bit windows on points of both curves and of their twists.

Following the [single-table method](#single-table-windowed-method), the point $(x,y)$ at scale $F$ is held as $(xF^2,yF^3)$, which lies on the curve with coefficients $-3F^4$ and $bF^6$. Now let the scale be the unknown root, $F=y$. Then $F^2=f$, the point is $(fx,f^2)$, the coefficients are $-3f^2$ and $bf^3$, and the final $x$ has the denominator $(FZ)^2=fZ^2$. Since the root appears in none of these, it is never computed, and the multiplication runs on the scaled curve:

```
f = x³ − 3x + b       Q = (f·x, f²)   on   v² = u³ − 3f²u + b·f³
chain                 [k]Q = (X : Y : Z),   first tangent L = 3(X − f)(X + f) at Q
d = f·Z²              x([k]P) = X/d,   accepted only if d is a non-zero square
```

When $f$ is a square, the scaled curve is isomorphic to the original one, and the chain computes $[k]P$ as usual. When $x$ is the $x$-coordinate of no point on the curve, $f$ is a non-square and the scaled curve is the quadratic twist ([Lean](../proofs/NistP/Formulas/PublicInput/XOnly.lean)).

<img src="../figures/04-xonly.png" width="540" alt="Top: the real curve y^2 = f in blue and its twist y^2 = −f in dashed purple on the same axes; the x axis is coloured by which of them lies over it, and together they cover it. Over x1 stand two open points of the curve, over x2 two open points of the twist. Lines lead from x1 and x2 down to two panels, each with the scaled curve v^2 = u^3 − 3f^2 u + b f^3, the point Q on it, its tangent and 2Q. The left panel is a copy of the curve, the right one a mirrored copy of the twist. Under both stands x = X/(fZ^2); left, f Z^2 a nonzero square: accept; right, f Z^2 non-square or zero: reject.">

*Figure 4.6. The method over the reals. The open points, which would need a square root, are not computed; for negative f the scaled curve is the mirrored twist.*

It is the last line of the program that separates the two cases. Additions may fail on the twist, yet for whatever $Z$ results, $d=fZ^2$ is either zero or a non-square. As for $f$, it is never zero, since a curve of odd order has no point with $y=0$. Validating the input thus comes down to a range check on $x$ and the test on $d$ ([Lean](../proofs/NistP/Protocol/Ecdh.lean) for $k\ne0$ and a chain that is correct on points of the curve). The call has to invert $d$ in any case, and the Legendre symbol of $d$ can be read from the steps of that inversion ([chapter 7](07-inversion.md#legendre-symbol)).

Unless the twist is as strong as the curve, an $x$-only method has to reject twist points (Bernstein and Lange, SafeCurves, [2024/1265](https://eprint.iacr.org/2024/1265), section 9). The order of the twist of P-384 is prime, while that of P-521 is $5\cdot7\cdot69697531\cdot635884237$ times a 461-bit prime ([Lean](../proofs/NistP/Spec/Facts.lean); the same small factors appear in [2025/1751](https://eprint.iacr.org/2025/1751)). The method here rejects twist points on both curves. Rejection is needed on P-384 as well: key validation prescribes it, and the recoding works modulo the order of the curve.

Two matters call for caution. One is that a square root can be confirmed by squaring it, whereas a Legendre symbol has no comparable check; the test must be trusted on the strength of its proof. That proof covers batches of steps over the integers under two divstep rules from chapter 7: half-delta, whose counter starts at $c=0$ ([Lean](../proofs/NistP/Inversion/SymbolInstances.lean)), and the period-three rule, whose signs and increments depend on the step number modulo three ([Lean](../proofs/NistP/Inversion/SymbolPublic.lean)). It also covers the half-delta step on 64-bit words ([Lean](../proofs/NistP/Inversion/SymbolTen.lean)).

The other is that the chain really does run on twist points with the secret scalar, and values can vanish there (the twist of P-521 has small subgroups). For that reason only the rejection may depend on that computation. If power analysis or operand-dependent timing ([chapter 13](13-constant-time.md)) is a concern, the public $f$ should be tested first, in variable time.

Windows and paired windows operate on the scaled curve. Its coefficient $-3f^2$ appears at the start of table construction and again in the first tangent of the chain. When the table uses the common denominator $F'$, that tangent equals $3(X-fF'^2)(X+fF'^2)$, and $d=f(F'Z)^2$. For the slope plane there is [an entry formula](../formulas/catalogue/doubling/plane-entry-xonly-5m5s.formula) starting from $x$. There are formula files for [the point $(fx,f^2)$](../formulas/catalogue/public/lift-from-x.formula) and for [recovering x](../formulas/catalogue/public/x-from-lift.formula).

Hamburg's ladder likewise starts from $y^2$ and merges the test into the final division. It carries the same warning about running on the twist ([2020/437](https://eprint.iacr.org/2020/437)). A windowed form for $a=0$ exists in libsecp256k1 ([pull request 1118](https://github.com/bitcoin-core/secp256k1/pull/1118)).

## Double-scalar multiplication

For secret scalars the two parts of $[k_1]G+[k_2]P$ are computed separately, each protected by its odd digits, and are joined with a single addition that masks make complete ([mul2_eq](../proofs/NistP/Protocol/Shell.lean) for a model of such a call, [addUnified_spec](../proofs/NistP/Protocol/ShellFormulas.lean) for the addition, [chapter 6](06-exceptions.md#two-base-points)). Neither ECDH nor ECDSA needs such a sum on secrets, so it runs as an [experiment](../bench/ablations/double-base/README.md): one bytecode program built around the combs or routines of key generation and ECDH. The two parts share an inversion, but the addition, its masks and the $y$-coordinate of $[k_2]P$, which ECDH does not return, cost most of what that inversion saves. The cost is 0.99 to 1.01 times that of key generation followed by ECDH, and 0.98 to 1.00 times with [a complete addition in XYZZ coordinates](../formulas/catalogue/addition/xyzz-complete-13m2s.formula) ([measurements](../bench/ablations/results/ice-lake/double-base.csv); portable, mulx and ifma on three cores, and avx2 on Zen 4).

The classical approach places the digits for $G$ inside the chain for $P$. That works for public scalars, where a failed addition leaves $Z=0$ and a complete path takes over ([chapter 8](08-verification.md#fast-path-and-complete-path)). Without such a fallback, which secret scalars rule out, incomplete additions make it unsound: $P$ can be any multiple of $G$, and for some valid $P$ the accumulator coincides with the point being added to it ([Lean](../proofs/NistP/Scalar/WindowDouble.lean)). Not much is lost in abandoning it, as the comb for $G$ has hardly any doublings to share.

The responder in an ephemeral exchange, who computes $[k]G$ and $[k]P$ from one and the same $k$, could also share an inversion, but no call does so. Both points have order $n$ when $P$ is valid, making the two results either both finite or both infinite, and both inverses are obtained from one inversion of $Z_1Z_2$ and three multiplications (Montgomery's trick, [Lean](../proofs/NistP/Field/Batch.lean)).

## Eight-way batches

Eight independent inputs let each lane take one point. This is the established approach to vectorizing for throughput, used by Intel's multi-buffer library and by Zhang, Cheng, Großschädl and Ryan ([2025/1658](https://eprint.iacr.org/2025/1658)). The layout can be the comb with one sign per base, a windowed method, or paired windows whose sums share an actual inversion (an idea for which there is no code), and a single final inversion covers all eight results.

An [experiment](../bench/ablations/eight/README.md) runs eight ECDH calls in this way in one bytecode program, using either the comb or six-bit windows. The comb is the quicker in vector backends. The table gives the time of one of its results as a fraction of the time of a single call, on Ice Lake, Granite Rapids, Zen 4 and Zen 5 ([measurements](../bench/ablations/results/ice-lake/eight.csv)). In ifma the single call uses the settings for its core, which include the routine for P-521 on Granite Rapids and 512-bit loops on Zen 5. In avx2 the single call runs the shared method, and the routine for P-521 [takes no longer](#comparison-of-the-layouts) than one result of the batch.

| backend | P-384 | P-521 |
|---|---|---|
| ifma, 512-bit registers | 0.94, 0.72, 0.87, 0.70 | 0.90, 0.81, 0.85, 0.75 |
| ifma, 256-bit registers | 1.03, 0.92, 0.92, 1.17 | 0.96, 1.05, 0.88, 1.25 |
| avx2 (Zen 4, Zen 5) | 0.87, 0.85 | 0.77, 0.75 |

The gain is moderate at best, because the single call already fills four lanes and runs its loops in assembly, whereas in the batch each sum and each multiplication costs a bytecode instruction. Full 512-bit registers also lower the clock of Ice Lake. Measured in cycles, the fractions on Ice Lake are 0.75 and 0.74.

Test kernels do not have the cost of bytecode and show more room for gain: with IFMA the quickest doubling of one point takes 1.35 to 2.6 times as long as its share in the quickest doubling of eight points ([measurements](../bench/ablations/results/ice-lake/vector.csv), rows `family` and `points`, on the same four cores). In these kernels the trade-offs between formulas are the same as in scalar code. On P-521 the doubling with seven multiplications is 7 to 9% ahead of the best of the standard, modified Jacobian and eight-multiplication tangent doublings for eight points. On P-384 the best of these doublings, which need fewer additions and subtractions, take 0.92 to 1.03 times as long as the doubling with seven multiplications ([chapter 2](02-doubling.md#comparison-and-measurements)).

The cost is memory: every lane has its own table and its own selected entries. The inputs share a denominator, which a zero scalar or an invalid point could make zero. In that case the experiment refuses all eight inputs, as the further calls for [eight keys or signatures](05-fixed-base.md#eight-way-batches) do. To keep the lanes independent, any such scalar or point can be replaced, under a mask, by a [dummy value](06-exceptions.md#reduction-to-integers) ([Lean](../proofs/NistP/Protocol/ApiEight.lean) for a model of eight calls made together).

## Alternatives

The ladder is the nearest alternative, and a strong one. Its code and stack use are much smaller, which may make it the better choice where there is no room for a table. The ladder is not used by any call; the steps below run as [test kernels](../bench/ablations/catalogue/README.md). [Hamburg's ladder](../formulas/catalogue/addition/ladder-coz-8m3s.formula) runs at 8M + 3S per bit, without a table and in six registers ([2020/437](https://eprint.iacr.org/2020/437)). Compared with those 11 multiplications, our windows use 10.3 per bit on P-384 and 9.4 per bit on P-521, counting their tables, and more of them are squarings. In four lanes the ladder spends three rounds on each bit, once the squared difference of its $x$-coordinates is carried in the state ([check](arguments/variable-base/facts.py)). A call of the routine for P-384 with IFMA, excluding its inversion, entry and exit, runs in the time of [2.9 to 3.1 rounds](#comparison-of-the-layouts) of the slope plane per bit, which by this count matches the ladder.

Of the ladder's three rounds, the middle one can be made lighter. The state of a step is two points $Q$ and $R$ that differ by $P$. The three lie on one line up to signs, so its slope satisfies $`m^2=x_P+x_Q+x_R`$. In Hamburg's state the $x$-coordinates are stored as differences. Holding one of them absolutely, as the twelve-multiplication ladder of Kim et al. does ([2017/669](https://eprint.iacr.org/2017/669)), lets this identity trade a multiplication for a squaring.

Hamburg also gets to 7M + 4S, with the multiplications in series. [One form](../formulas/catalogue/addition/ladder-absolute-7m4s.formula) of the step with an absolute coordinate reaches that count in three rounds, with two squarings and [one multiplication occupying two lanes](10-field-vector.md#one-round-across-lanes) in the middle round ([Lean](../proofs/NistP/Formulas/Addition/LadderAbsolute7m4s.lean)), and [a second form](../formulas/catalogue/addition/ladder-absolute-6m5s.formula) uses 6M + 5S ([Lean](../proofs/NistP/Formulas/Addition/LadderAbsolute6m5s.lean)). Both run in three rounds of four ([Lean](../proofs/NistP/Formulas/Schedules.lean)). Compared with the 8M + 3S step they need more additions and subtractions, and they help only when those cost less than the squarings save.

Further arrangements are gathered in the table. A round is four multiplications, and $X$, $N$, $Z$, $L$ denote the tangent coordinates.

| approach | disadvantage | when it is useful |
|---|---|---|
| right-to-left evaluation that adds into buckets in idle lanes | both operands projective, and every bucket read and written back under masks | a latency-bound core with ports left idle |
| triplings | 14 multiplications for 1.58 bits, some 9 per bit versus 7 or 8 ([17 multiplications](../formulas/catalogue/doubling/plane-tpl-12m5s.formula) in the slope plane); [four rounds of four](../formulas/catalogue/lanes/tpl-frame-4r4.formula) make 2.52 rounds per bit, versus two in the slope plane | not in competition with these doublings |
| merging three or four digits, or two of six bits | more digits add a second level of sums, and the gain is small; two digits of six bits double the tables and, by the [cost model](#choice-of-digit-widths), run about 2% slower than two digits of five bits | three or four digits of four bits are as fast as two digits of five bits, or up to 2% faster when additions on the chain are slow |
| leaving $Z$ out of consecutive doublings and multiplying its factors afterwards in lanes | an [estimate](arguments/comb-counts/out/counts.txt) for P-384 with IFMA on 512-bit registers gives 265 operations per doubling instead of 301, with 27 deferred, but the doubling becomes latency-bound and gains at most 3% | doublings without additions between them, when the sole bound is the execution ports |
| removing $Z$ from tangent coordinates and restoring it later | $X$, $N$, $L$ reveal $Z^4$ and $Z^6$ (as $ab\ne0$) and from them $Z^2$, but never the sign of $Z$ ([check](arguments/variable-base/facts.py)); a root takes about one squaring per bit, as much as the saving | a chain without additions, in which only $x$ is required |

## Implementation

The table names the code that runs each layout. The other methods within one row differ in [their doublings and additions](../code/small/C.md#other-methods-and-layouts). The cores on which each routine is chosen are listed in [MACHINE.md](../code/small/MACHINE.md#routines), the designs are set out in [appendix A](A-lifting.md#design-of-the-routines), and the timings are in [appendix E](E-results.md#routines-against-programs).

| layout | runs in, P-384 | runs in, P-521 | [other methods](../code/small/c/windows.c), both curves |
|---|---|---|---|
| [single table](#single-table-windowed-method) | routines in general registers ([x86-64](../code/small/gen/times384x.go), [AArch64](../code/small/gen/times384.go)) and in [SVE2](../code/small/gen/svetimes.go) | routines in general registers ([x86-64](../code/small/gen/times521x.go), [AArch64](../code/small/gen/a64times.go)) | SEVEN, SEVEN_FIRST, EIGHT, SLOPE, SIX |
| [paired windows](#paired-windows) | | routines with [IFMA](../code/small/gen/paired521.go) and [AVX2](../code/small/gen/times521.go) | PAIRED, TRIPLED, NINE |
| [run-time comb](#run-time-comb), wider digits | routines with [IFMA](../code/small/gen/split384.go) and, for verification, [in floating point](../code/small/gen/open384.go) | | SPLIT, ROUNDS |
| [one sign per base](#one-sign-per-base) | main calls | main calls | |

The routine in floating point runs [only on public data](../code/small/MACHINE.md#verification-in-floating-point), and ECDH never uses it. The other methods build their tables from sums and differences of the points $2^iP$, which they obtain from the slope plane.

In the C implementation, which the Rust implementation mirrors, [`fastp_ecdh`](../code/small/c/curve.c) first tests the point for validity. When the shared method is used, the test is made as the point enters the slope plane and adds one multiplication at that step; the table is built afterwards. Nothing in this work is secret except the [random scale](#random-scale). The lookups, column steps and inversion that follow make up one *call on the secret*, a single run of a [bytecode program](../code/small/MACHINE.md#bytecode-programs) (a fixed list of instructions) on the secret scalar, returning $x([k]P)$ for $`0<k<n`$ and an error otherwise. Where a routine multiplies, the call on the secret also scales the point, and a single instruction runs the routine with its tables. ECDH with stored tables does not run a routine.

### Proofs

Most of the theorems that this chapter links to deal with scalars, group elements and formulas. Outside the cases named in chapter 6, no exceptional case arises in [windowed chains](../proofs/NistP/Scalar/WindowSchemes.lean), [paired windows](../proofs/NistP/Scalar/Merge.lean), [columns of the run-time comb](../proofs/NistP/Scalar/SplitThm.lean) or [twenty plans for tables](../proofs/NistP/Scalar/TablePlans.lean), and the results are instantiated for [combs with two, four and eight bases](../proofs/NistP/Scalar/SplitPlans.lean). The results on run-time combs and tables stand as mathematics; the proofs of the code reach their layouts [by other theorems](06-exceptions.md#routines-and-other-methods). Separate files cover the twists ([point count](../proofs/NistP/Spec/Twist.lean), [factors](../proofs/NistP/Spec/Facts.lean)).

For its call on the secret, the assembly shared by C and Rust has one theorem per backend and curve, for instance [`secret_ifma384`](../proofs/NistP/Small/X86/SecretIfma384.lean) and [`runs384`](../proofs/NistP/Small/A64/Main384.lean) ([list](../proofs/NistP/Small/README.md#state)). Each proves [that call's result](#implementation) for the assembly in our models of the processors, assuming the table is correct, and the same list names the theorems on the test and on the table.

Each of the eight routines for $[k]P$ on secrets has [a theorem on its text](../proofs/NistP/Small/Routine/Stated.lean): for $`0<k<n`$ and a finite point of the curve in reduced Jacobian coordinates, with an output that does not overlap the inputs, it writes Jacobian coordinates of $[k]P$, touches only its buffers, stack and constants, and runs in constant time in the model. The statements fix the processor's settings as the call sets them ([details](../proofs/NistP/Routines/README.md#what-is-proved)). Further theorems extend this to the call on the secret that wraps the routine, together with its clearing, for instance [on P-384 in mulx](../proofs/NistP/Small/X86/Parts/JoinedMulx384By11n12.lean). For the other methods, [Lean proves](../proofs/NistP/Small/Chained.lean) that the tables are right and that ECDH gives $x([k]P)$ for $`0<k<n`$, and [further theorems](../SOUNDNESS.md#other-methods-and-layouts) cover their programs on the assembly of the backends for AArch64. The experiments are tested.

For the C implementation the result is proved on the source text or LLVM IR, for all cases under [conditions](../SOUNDNESS.md#c-and-rust-as-text-or-ir) that include gcc's switches, a *stand-in* (a function that takes the place of a call) for any assembly and an output that does not overlap the inputs, and otherwise in [listed cases](../SOUNDNESS.md#c-and-rust-as-text-or-ir). For the Rust implementation it is proved on [its translation to Lean](../proofs/NistP/Small/Aeneas/README.md), for all inputs, under the premises listed there. [SOUNDNESS.md](../SOUNDNESS.md#claims) gathers these claims and those about the Go implementation, together with what each claim trusts.
