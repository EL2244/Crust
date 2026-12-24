# 7. Inversion

A scalar multiplication with an affine result finishes with a single field inversion. The inversion cannot be spread across vector lanes, and in the fastest calls as much as [19% of the time](#share-of-a-scalar-multiplication) is spent on it. We invert in constant time with a variant of Bernstein and Yang's divstep algorithm. On x86-64 the fastest form is in the [backend](../code/small/MACHINE.md#backends) ifma (the 52-bit multiply-add in four lanes) of the assembly that our [C and Rust implementations](../code/small/README.md) share. On Ice Lake it inverts modulo $p$ in 4.2 thousand cycles on P-384 and in 5.6 thousand on P-521, whereas AWS-LC takes 7.4 thousand on P-384 and 10.9 thousand on P-521. The other backends are treated in the [last section](#implementation).

The algorithm is a binary GCD in which every decision depends only on the low bits. Its roughly one thousand steps operate on single words and depend on one another in sequence. The cost is therefore the step count times the cycles per step. The following four results either reduce that cost or justify the step count.

- [A divstep in ten x86-64 instructions](#a-ten-instruction-divstep) whose dependency depth is three cycles. Scaling the words lets a single instruction make the step's main decision.
- [A rule with public signs of period three](#divsteps-with-public-signs), whose signs and counter increments depend only on the step number modulo three. Compared with the usual [half-delta rule](#divsteps) (Bernstein and Yang's divstep started at $\delta=1/2$), it requires 15% more steps, each of seven or eight instructions at depth two. Inside the IFMA inversion, with whichever representation of the counter is better on each core, half-delta takes [13 to 16%](#measured-gain) longer (computed for batches that fit it) on Ice Lake and Granite Rapids and about the same time on Zen 4.
- [Step bounds](#step-bounds) for both rules, proved in Lean via invariant families of polygons. For every reduced input an inversion needs at most 883 steps (usual rule) or 1,014 (period three) at 384 bits, and 1,199 or 1,377 at 521.
- [An update of the multi-word values in vector lanes](#interleaving-the-update), interleaved with the next batch of steps, as in the work of Bernstein and coauthors. In the backend ifma, this update lengthens a batch by at most 7%.

Apart from the timings, these results do not depend on the two curves. The steps, the rule and the bounds hold for any odd modulus and reduced inputs coprime to it, and the bounds have closed forms for every size. The form of the modulus matters only for the reduction of the cofactors.

An implementer should keep three limits in mind. The step count [cannot be confirmed by testing](#conditions-and-limits) and must come from the bound for whichever rule is used. Code that uses only the sign of the final GCD must first reduce an input equal to the modulus. In x86-64 assembly, the steps in general-purpose registers pass a secret index to `bzhi`, whose constant timing is [an assumption](13-constant-time.md#assumptions-about-instruction-timing).

Timings are for warm calls and count core cycles, and unless stated otherwise they measure the C implementation. Where three figures appear, they are for Ice Lake / Granite Rapids / Zen 4. To compare rules and steps we [exchange them inside the IFMA inversion](../bench/ablations/divsteps/README.md) and give each an equally long search for its instruction schedule. We compare forms of the update, and steps in vector lanes, in [a compiled inversion with exchangeable parts](../bench/ablations/methods/README.md). Lean° marks a theorem that also trusts compiled evaluation ([chapter 1](01-problem.md#notation-and-conventions)). Within listings and folded sections, variable names have local scope.

## Share of a scalar multiplication

The inversion's share of a key generation is 8 to 12% in scalar code (mulx) and 13 to 19% in vector lanes (ifma). In ECDH, whose variable-base multiplication $[k]P$ is much longer, the share is 1.4 to 3.6%.

| share of key generation | mulx | ifma |
|---|---|---|
| P-384 | 12 / 11 / 9% | 19 / 17 / 19% |
| P-521 | 11 / 10 / 8% | 14 / 14 / 13% |

The share grows since the lanes cut the time of the additions far more than that of the inversion. On Ice Lake, in a key generation on P-384, switching from mulx to ifma reduces the rest of the call, mostly the additions of [chapter 5](05-fixed-base.md), from 53 thousand cycles to 18 thousand. The inversion drops only from 7.2 thousand cycles to 4.2 thousand, and its share grows from 12% to 19%.

<img src="../figures/07-share.png" width="540" alt="Horizontal bars of the core cycles of one key generation on Ice Lake, for the backends portable, mulx, avx2, ifma128 and ifma on both curves and for ifma with its routine on P-384, on one axis, each bar split into the inversion and the remainder. The inversion, at the left of each bar, costs between 4 and 13 thousand cycles while the bars shrink from 96 to 22 thousand (P-384) and from 154 to 40 thousand (P-521); its share is between 10 and 19 percent on P-384 and between 9 and 15 percent on P-521.">

*Figure 7.1. Share of the inversion in one key generation on Ice Lake.*

Each share is the time of one inversion in a chain of ten divided by the time of a whole call, and the two are [timed separately](../bench/ablations/results/summary.csv). On these three cores, key generation on P-384 with ifma runs $[k]G$ as [a routine](../code/small/gen/comb384.go), and without that routine the share is 17 / 15 / 16%; the other calls in the table run bytecode programs. When the shares are [measured inside these calls](../bench/ablations/layouts/README.md#results), as the difference in time between two truncated bytecode programs, they differ by less than two points from the shares in the table.

An affine result needs $1/Z$, and the denominator $Z$ is not known until the last addition finishes. Inverting early the part that is known gains nothing, because the last factor alone costs as much to invert as the full product. Several independent calls may [share one inversion](03-addition.md#standard-formulas). A lone call cannot do this.

## Divsteps

In portable and scalar code a GCD is quicker than Fermat inversion by a factor of 4 to 9 on the three cores, since the serial part of its work can run on individual words. Fermat inversion $x^{p-2}$ requires a chain of dependent squarings, one per exponent bit. We time a chain with as many squarings as $p$ has bits. Each squaring is a bytecode instruction, so its time includes its decoding, loads and stores. On the three cores it takes 3.9 to 4.8 times as long as a divstep inversion in portable code and 4.5 to 9.1 times as long in mulx ([measurements](../bench/ablations/results/summary.csv)). With four lanes, such a chain fills one of them, and the factor is 9 to 15.

In the textbook binary GCD the sizes of two multi-word numbers are compared, and that means looking at their top bits. Bernstein and Yang ([2019/266](https://eprint.iacr.org/2019/266)) drop the comparison and keep a small counter $c$, an estimate of how many bits shorter $g$ is than $f$. Their divstep acts on an odd $f$ and an arbitrary $g$, with the counter going up by one when $g$ is halved and changing sign when $f$ and $g$ are swapped:

```math
(c,f,g)\mapsto\begin{cases}(c+1,\ f,\ g/2) & g \text{ even: halve}\\ (c+1,\ f,\ (g+f)/2) & g \text{ odd},\ c<0\text{: add}\\ ({-c},\ g,\ (g-f)/2) & g \text{ odd},\ c\ge 0\text{: swap}\end{cases}
```

To invert $x$ with $`0\le x<p`$, begin at $(c,f,g)=(0,p,x)$. Unless $x=0$, the final state has $f={\pm1}$: the steps leave the GCD unchanged and make the numbers shrink. The inverse is recovered from cofactors $d,e$ satisfying $f\equiv dx$ and $g\equiv ex \pmod p$, initialised to $0,1$ and transformed by the same linear maps as $f,g$. Finally $1/x=fd$, and for the input 0 the output is 0 ([Lean](../proofs/NistP/Inversion/InverseCurves.lean)).

In Bernstein and Yang's formulation the counter is $\delta=c+1/2$, with initial value $\delta=1$. Wuille and Maxwell noticed that starting from $\delta=1/2$, equivalently $c=0$, reduces the worst-case [bound](#step-bounds) from 2.83 to 2.30 steps per bit. This rule is known as half-delta and is used by libsecp256k1 and s2n-bignum.

The decision of a step depends only on $c$ and the lowest bit of $g$. Consequently the decisions of $k$ consecutive steps depend on nothing more than $c$ and the low $k$ bits of $f$ and $g$, and can be computed on individual words. Each of the three maps is linear, and on the full values $k$ steps act as an integer matrix ([Lean](../proofs/NistP/Inversion/Matrix.lean)):

```math
2^k\begin{pmatrix}f'\\ g'\end{pmatrix}=\begin{pmatrix}u&v\\ q&r\end{pmatrix}\begin{pmatrix}f\\ g\end{pmatrix},\qquad {|u|}+{|v|}\le 2^k,\quad {|q|}+{|r|}\le 2^k .
```

An inversion loops over batches of divsteps. Each batch performs 48 to 60 steps on words (half as many in [assembly without IFMA](#implementation)) and outputs a matrix for the update to apply to the multi-word values $f,g,d,e$. The form of the modulus matters for the reduction of $d$ and $e$ and nowhere else, so the same code, with that reduction made for the group order $n$ or for a general odd modulus, inverts modulo $n$.

## A ten-instruction divstep

Ten x86-64 instructions suffice for a divstep together with its matrix column ([Lean](../proofs/NistP/Inversion/PackedSteps.lean), on 64-bit words). Each step both updates the low words of $f$ and $g$ and accumulates the matrix. Packing combines the two jobs into one, and choosing the scaling appropriately then makes the packed step shorter.

Roughly a thousand steps execute serially, and at that count one cycle per step accounts for up to 5.5% of a key generation on P-384 with ifma on Zen 4. A baseline that we wrote for the same step, in thirteen instructions built from tests and conditional moves, makes an inversion with the same update in IFMA [12 to 25%](../bench/ablations/results/summary.csv) slower.

### Packing the matrix

Bernstein and coauthors ([EUROCRYPT 2026](https://doi.org/10.1007/978-3-032-25336-1_21), section 5.2) and s2n-bignum accumulate the matrix in the words that already hold $f$ and $g$. The steps are linear and look at low bits only. A high power of two added to $g$ therefore changes no decision and ends up multiplied by the second column $(v,r)$ of the matrix. We name this added power the marker.

A batch is divided into two inner batches (assembly without IFMA runs [one per update](#implementation)). An inner batch runs 26 steps on the low 26 bits $`f_0,g_0`$, with the marker $2^{55}$. If $`f_1,g_1`$ is the result without the marker, then

```math
(f_0,\ g_0+2^{55})\ \mapsto\ (f_1+2^{29}v,\ g_1+2^{29}r),\qquad 2^{26}f_1=uf_0+vg_0 .
```

The column $(v,r)$ turns up in the high bits, and no instruction is added to get it. The other column needs no marker, since solving the last equation for $u$ gives $`u=(2^{26}f_1-vg_0)/f_0`$, and $q$ is found similarly. That computation is a division modulo a power of two, and it runs outside the critical path.

The next inner batch needs new low bits, and obtaining them does not have to wait for the division. Let $`f_h,g_h`$ be the bits above the lowest 26, in terms of which $`f'=f_1+uf_h+vg_h`$. Since $`u\equiv{-v}g_0/f_0 \pmod{2^{26}}`$, the new low bits are $`f_1+v\gamma`$ and $`g_1+r\gamma`$, with $`\gamma=g_h-(g_0/f_0)f_h`$. The word $\gamma$ is independent of the steps and is ready before they finish. We give the name hand-over to this short computation between inner batches.

Bernstein and coauthors and s2n-bignum both pack the two columns, in inner batches of 20 steps. Packing one column leaves room for up to 31 steps (27 under the scaling of the next section) and cuts the number of hand-overs.

### Scaling the words

The packed step in s2n-bignum is thirteen x86-64 instructions long. The step adds $\pm f$ to $g$ when $g$ is odd and nothing when $g$ is even. Branch-free code consequently has to choose between $f$ and 0 according to the parity of $g$, and the usual way is to form a mask and then apply it.

Under a suitable scaling the selection takes one cycle. Keep $A=64f$ and $B=128g$. This choice puts 128 in the low byte of $B$ when $g$ is odd and 0 when $g$ is even. The instruction `bzhi(A, B)` keeps as many low bits of $A$ as that byte indicates. For 128 this means all of them, and the result is $A$ or 0.

The two scalings fit together. The halved word $H=B/2$ equals $64g$ and is scaled like $A$. Consequently $H\pm A=128\cdot(g\pm f)/2$ is the new $B$, and after a swap $H$ serves as the new $A$.

When $g$ is odd, the step adds if $`c<0`$ and subtracts and swaps if $c\ge0$. The listing uses $T$ for $A$ or 0, $z$ for the sign mask of $c$, $s$ for the swap condition, and $i$ and $m$ for the two candidates for the next counter.

```
cycle 1   T = bzhi(A, B)   H = B >> 1   z = c >> 63   i = c + 1   m = −c
cycle 2   s = (z < T, unsigned)         X = T xor z
cycle 3   B' = H − X       A' = s ? H : A             c' = s ? m : i
```

The shifts being arithmetic, $z$ is 0 or all ones. For $c\ge0$, the mask $z$ is 0, the comparison checks whether $g$ is odd, and $B'=H-T$. For $`c<0`$, comparing with all ones gives false and no swap happens; $X$ is the complement $-T-1$, and $B'=H+T+1$. The extra 1 has no effect on the next $T$ and drops out at the next shift, a clever trick of Dettman's ([libsecp256k1, pull request 1031](https://github.com/bitcoin-core/secp256k1/pull/1031)). The swap condition $s$ is the carry flag of the step's sole comparison, and two conditional moves read it.

<img src="../figures/07-step.png" width="540" alt="Top: two 64-bit words drawn to scale, each with a matrix entry in the high bits and the low bits of f or g below; the low byte of B is 128 or 0 according to the parity of g. Middle: the ten instructions of the half-delta divstep in three rows, one row per cycle, with dependencies on the critical path marked in orange. Bottom: the seven or eight instructions of the divstep with a public sign, in two rows.">

*Figure 7.2. Packed words at the end of an inner batch, and data flow of the half-delta step and of the public-sign step from the next section (one step in three lacks the dashed increment, and the shared negation is left out).*

Spread over the four integer ports of Ice Lake or Zen 4, ten instructions occupy 2.5 cycles, and the dependencies need 3. A step timed in isolation runs in 4.0 cycles on Ice Lake, 3.3 on Granite Rapids and 3.1 on Zen 4. The dependency loops through $A$, $B$ and $c$ are coupled and leave almost no slack (orange in Figure 7.2). A critical instruction can lose a cycle behind a less urgent one, because the core [assigns a port](11-machine.md#instruction-scheduling) long before an instruction is ready. This explanation is inferred from timings.

<details><summary>Instruction count, hand-over, short inverse and other forms of the step</summary>

The step copies no registers. `bzhi`, `sarx` and `lea` write to a third register, all other instructions work in place, and $B$ and $H$ trade roles from one step to the next ([listing](arguments/divstep-rules/out/listings.txt)). The thirteen-instruction baseline of this section is a form of the same rule that we wrote without `bzhi`. Timed in isolation, this baseline takes 4.5 / 4.4 / 3.9 cycles per step. The backends avx2 and mulx [run the ten-instruction step](../code/small/gen/words_x86.go) and do the shift in place after `bzhi` has read $B$.

The [instruction schedule](12-search-measure.md#searching-for-instruction-schedules) matters as well. The IFMA inversion, left in the order in which the generator writes it, takes 9 / 13 / 2% more time than in its [stored order](../code/small/gen/README.md#orders), which is the same on all cores, and 10 / 15 / 12% more than in the best order found on the core itself ([measurements](../bench/ablations/results/summary.csv)).

For the hand-over, write $`f=f_0+2^{26}f_h`$ and $`g=g_0+2^{26}g_h`$. The scaled words are $`A=64f_1+2^{35}v`$ and $`B=128g_1+\epsilon+2^{36}r`$ with $`\epsilon\in\{0,1\}`$. The entries follow from them as $v=(A+2^{34})\gg35$ and $r=(B+2^{35})\gg36$.

Reading the column two bits lower, with shifts by 33 and 34, multiplies its entries by four, so the matrix of two inner batches is scaled to $2^{56}$, the scaling used in the proof on registers below. In the shared assembly, [the IFMA inversion](../code/small/gen/invert52.go) uses the same shifts, but its marker itself is two bits lower and is negative in the second inner batch. A hand-over is a rounding, a shift, a multiplication and an addition. Estimated from its operations, it takes six cycles in the shortest x86-64 form. An inner batch of 25 steps started with the marker used for 26 steps accumulates twice its matrix, and every formula is valid as in the case of 26.

There are proofs for the packing, the first column and the hand-over ([Lean](../proofs/NistP/Inversion/PackedGroup.lean)), for the rounding shifts ([Lean](../proofs/NistP/Inversion/PackedScaled.lean)) and for an inner batch of at most 26 steps on registers ([Lean](../proofs/NistP/Inversion/InverseAsm.lean)). In these proofs $B$ is the register `g`, and $c$ appears as `y`.

The first column for 26 steps needs $`1/f_0`$ to 28 bits. The value $w=(3f)\oplus({-4})$ matches $-1/f$ to 5 bits. The cubic iteration $w(h(h+3)+3)$ with $h=fw$ lifts the precision to 15 bits, and $w(2+fw)$ then lifts it to 30 ([check](arguments/divstep-words/out/words.txt)). [The compiled experiment](../bench/ablations/methods/invert.h) uses this sequence of iterations. Our implementations, by contrast, square the error three times, which gives up to 40 bits, or 32 bits in code that multiplies 32-bit words. The shared assembly with IFMA and the amd64 assembly of our [Go implementation](../go/README.md) compute this inverse in vector lanes.

Without special instructions, one can take advantage of $f$ being odd and keep $(f-1)/2$. In that form, negation is a complement. In the variables $x=({-f}-1)/2$ and $t={-1}-c$ the step amounts to twelve operations ([Lean](../proofs/NistP/Inversion/PackedSteps.lean)). The [C and Rust implementations](../code/small/c/modulus.c) and the [Go implementation](../go/modulus.go) use it as their portable step. It is also a packed form of the masked step in libsecp256k1:

```
z = t >> 63      o = −(g and 1)      s = z and o
g' = (g >> 1) − ((x xor z) and o)      x' = x − (g' and s)      t' = (t xor s) − 1
```

Storing $g-1$ instead of $g$ in assembly removes the $+1$ of a complement. The code does not need this option.

A negative marker $-2^{63}$ allows the two words of the twelve-operation step to accommodate 31 steps ([Lean](../proofs/NistP/Inversion/PackedWide.lean)), an option the code does not take.

One can also write a step of nine x86-64 instructions that updates the counter by an exclusive or with the swap mask. In that step the counter is stored as $2^{63}+2c$ plus one stray bit that never grows ([Lean](../proofs/NistP/Inversion/PackedMore.lean)). Its dependency loop, however, is four cycles long. Bernstein and coauthors mention inner batches of 30 steps with two columns and a longer step. s2n-bignum has a nine-instruction step on AArch64, and Pornin ([2020/972](https://eprint.iacr.org/2020/972)) packs two matrix entries into a dedicated register.

</details>

## Divsteps with public signs

The half-delta rule derives both the swap and the sign from the counter $c$. The period-three rule retains the counter to decide the swap but draws the sign from a fixed public pattern. Its bound, 2.65 steps per bit, is 15% above that of half-delta. In exchange it needs 19.4 instructions per bit compared with 23 for half-delta, and its dependency loops are two cycles long rather than three. With the update in IFMA, this makes a full inversion faster on Ice Lake and Granite Rapids, while on Zen 4 the two rules are level ([measurements](#measured-gain)).

### Fewer steps or cheaper steps

A substantially lower step count appears difficult to achieve with rules that halve once per step and decide on the basis of the parity of $g$, a counter and a small state. [Searches](arguments/divstep-rules/) over two large classes (described at the end of this section) compare [hull bounds](#invariant-polygons), that is, upper bounds on the step count derived from convex hulls of the reachable pairs $(f,g)$. No searched rule whose counter is kept in units of 1, 1/2, 1/3 or 1/4 beats half-delta. The best sign automaton found, a two-state machine choosing the sign of each step, saves 0.6–0.7% of the steps, a gain that adding an eleventh instruction to a ten-instruction step would more than offset. Rules based on size comparison fall outside both classes and are treated under [alternatives](#alternatives).

Steps can be made cheaper. Of the ten instructions, six deal with the counter and the sign. Removing both, and swapping every time $g$ is odd, leaves four instructions, and on random inputs the rule runs at [2.33 steps per bit](arguments/divstep-rules/out/facts.txt), near the half-delta bound of 2.30. Yet its worst case is at least quadratic: with modulus $2^n-1$ the input 1 runs for $n(n+1)/2$ steps, which is 135,981 on P-521 ([argument](arguments/divstep-words/README.md#the-rule-without-a-counter)).

### The period-three rule

A middle course keeps the counter for the swap but makes the sign public. Whether $f$ is added or subtracted is then determined by the step number $j$ and nothing else, and is written into the program. Either sign is correct, for each preserves the GCD and makes $g\pm f$ even; the sign has no effect beyond the rate of convergence.

With the names used in the listing above, $B'=H\pm T$ is computed without a mask. For the swap, the counter is represented as $2^{63}+c$, whose top bit tells whether $c\ge0$. A second `bzhi` returns this word for odd $g$ and 0 for even $g$, and the sign flag it sets is the swap condition. The listing loses its cycle 2, and eight instructions are left, with dependency loops of two cycles (Figure 7.2, lower half).

Once the sign is decoupled from the counter, more steps are needed, and the obvious sign patterns have [bounds](arguments/divstep-rules/out/named.txt) above three steps per bit. Leaving out the increment of the counter in one step of three improves convergence. In the rule below, the sign is now $s$ and the increment $a$, both functions of the step number:

```math
\begin{array}{c|ccc} j \bmod 3&0&1&2\\ \hline s&-1&-1&+1\\ a&0&1&1\end{array}\qquad
(c,f,g)\mapsto\begin{cases}(c+a,\ f,\ g/2) & g\text{ even}\\ (c+a,\ f,\ (g+sf)/2) & g\text{ odd},\ c<0\\ ({-c},\ g,\ (g+sf)/2) & g\text{ odd},\ c\ge0\end{cases}
```

The [next section](#step-bounds) provides a certificate for this rule's bound, namely a family of polygons accepted by a checker whose soundness is proved in Lean. The inversion built on the rule is proved modulo both primes ([Lean](../proofs/NistP/Inversion/InverseThree.lean)). Why the rule converges this well is not understood.

Leaving out the increment spares one instruction per three steps. It spares a second because the step that follows can reuse the negated counter: if there was no swap, $c$ has not changed, and if there was one, the counter is now at most 0 and the next step can swap only at $c=0$. A group of three steps uses two negations ([Lean](../proofs/NistP/Inversion/PackedPublic.lean)) and 22 instructions; half-delta uses 30 for the same three. The two middle rows of the table have public signs and keep every increment.

| rule | steps per bit (bound) | instructions per step | cycles in the dependency loop |
|---|---|---|---|
| half-delta | 2.30 | 10 | 3 |
| always subtract | 3.2 ([Lean](../proofs/NistP/Inversion/CountOther.lean)) | 8 | 2 |
| signs $-,-,+$ | 3.06 ([hulls in floating point](arguments/divstep-rules/out/named.txt)) | 8 | 2 |
| period three | 2.65 | 22 per three steps | 2 |

Figure 7.3 widens the comparison to the chapter's main rules, including several that are listed under [alternatives](#alternatives).

<img src="../figures/07-rules.png" width="540" alt="Scatter plot of divstep rules at 521 bits, with worst-case steps per bit on the horizontal axis, instructions per step on the vertical axis, and the curve of 23 instructions per bit through the half-delta rule. Two steps merged lie on the curve; radix 4, the δ = 1 rule and always-subtract lie above it. The period-three rule lies below it, as do steps that use size comparison, which need longer hand-overs, and the rule without a counter, which has no useful bound. Digits give cycles in the dependency loop; filled marks have a certified bound and ticks show the mean over random inputs.">

*Figure 7.3. Operation counts for divstep rules at 521 bits, with a combined double step counted as one. Instruction and cycle counts are upper bounds taken from [listings](arguments/divstep-rules/README.md#listings), assuming one cycle per instruction. An open mark indicates a bound computed in floating point or, for size comparison on words, one that relies on [a check of all 13-bit inputs](arguments/divstep-words/README.md#steps-that-compare-sizes).*

### Measured gain

We time the period-three step with two representations of the counter, both described at the end of this section. In the first, $c$ and $-c$ share one word. In the second, the counter is held in a byte, and a byte comparison replaces the second `bzhi`. A half-delta step timed in isolation uses 1.2 to 1.3 times the cycles of the better of the two. Extra steps mean extra batches, each of which includes hand-overs and an update. A full inversion therefore gains less, and its gain grows as the update gets shorter.

| cycles per step, in isolation | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|
| half-delta | 3.98 | 3.29 | 3.10 |
| period three, both signs of the counter in one word | 3.02 | 3.04 | 2.68 |
| period three, counter in a byte | 3.15 | 2.68 | 2.52 |

| inversion, half-delta over period three, P-384 and P-521 | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|
| batches of 51 steps | 1.17, 1.16 | 1.19, 1.18 | 1.05, 1.03 |
| computed for batches that fit half-delta | 1.13, 1.13 | 1.16, 1.16 | 1.01, 1.01 |

The second table comes from an experiment that exchanges the steps inside the IFMA inversion of the shared assembly but leaves the hand-overs and the update unmodified ([method](../bench/ablations/divsteps/README.md), [measurements](../bench/ablations/results/summary.csv)). Every form is timed on each core in the best of several [searched schedules](12-search-measure.md#searching-for-instruction-schedules), and period three uses whichever of its two representations of the counter is better. Batches of 51 steps give half-delta more steps than it needs. The last row computes a correction for this surplus, for 17 batches of 52 steps or 24 batches of 50, and after this correction half-delta is 13 to 16% slower on the Intel cores. The corrected gap on Zen 4 is smaller than the variation between two searches, whose results differ by no more than 3%.

The shared assembly has a single order for all cores, and on Zen 4 it takes 10% longer than the best order of the same form. Compared with the unmodified code, half-delta in its best order and in batches of 51 steps takes 1.10 to 1.18 times as long on the Intel cores and 0.94 to 0.96 times as long on Zen 4.

Which representation of the counter is best varies from core to core. Keeping both signs in one word makes an inversion 4% faster on Ice Lake, but 13% slower on Granite Rapids and 2% slower on Zen 4. The main calls have one assembly text for all cores, so they keep the counter in a byte everywhere they run period three on x86-64, and the representation with both signs runs only in the experiment. AArch64 has conditional negation and increment as single instructions and needs neither representation. In C and Rust, the backends avx2 and mulx retain half-delta.

<details><summary>Searches over rules, and representations of the counter</summary>

The searches for fewer steps cover 19,456 rules with fractional counters and the $2^{21}$ two-state sign automata, evaluated by hulls in floating point ([next section](#step-bounds)). Each counter rule gets a run at 32 bits, with a second run at 128 for the ones no more than four steps off half-delta ([output](arguments/divstep-rules/out/frac.txt)). The automata all start with a 16-bit run, after which the survivors are filtered at 32, 64 and 128 ([output](arguments/divstep-rules/out/auto.txt)). Only the first pass is exhaustive. Computed with integer hulls, [the best automaton](arguments/divstep-words/README.md#a-rule-with-fewer-steps-than-half-delta) gets to $g=0$ in no more than 879 steps at 384 bits and 1,192 at 521. Half-delta requires precisely 884 and 1,200 steps, one fewer than its hull counts ([next section](#step-bounds)).

A further search, of neighbouring rules and again by hulls on 32-bit inputs, takes in every sign pattern for periods 3 to 10, with increments bounded by 3 at period 3, by 2 at periods 4 to 7 and by 1 at periods 8 to 10 ([program](programs/divstep_rules.cpp)). None of these rules beats the bound of period three at 32 bits, nor at 128 bits among those within four steps of it ([output](arguments/divstep-rules/out/period.txt)).

With every increment kept, the best rule comes to [2.78 steps per bit](arguments/divstep-rules/out/signs.txt), at period 8. An idea from outside this class negates $f$ conditionally in one step of three ($f\mapsto -f$ when $g$ is odd and $`c<1`$, signs $-,+,+$). For $g=0$ at 521 bits its bound, in floating point, is 1,318 steps, compared with 1,379. The smallest number of instructions that can implement that rule has not been determined.

The first representation, best on Ice Lake, holds both signs of the counter in one word. A step uses $c$ and $-c$ simultaneously, but `neg` works in place. The word is $W=(2^{31}+c)+2^{32}(2^{31}-c)$: negation is then a rotation by 32 (`rorx`, which writes to a third register and leaves the flags unchanged), an increment is the addition of $1-2^{32}$, and the swap condition is bit 31 of `bzhi(W, B)`. The total is 22 instructions.

The second representation places the counter in a byte and is better on Granite Rapids and Zen 4. Public signs make the low byte of $B$, read as signed, exactly 0 or, for odd $g$, $-128$, and $c-({-128})$ overflows a byte precisely when $c\ge0$. As a result, a single byte comparison sets the swap flag, replacing the second `bzhi` ([Lean](../proofs/NistP/Inversion/PackedPublic.lean), for both representations). The gain is largest on Granite Rapids, whose throughput is [one `bzhi` per cycle](../bench/uarch/results/prices-granite-rapids.csv), compared with two on Ice Lake and Zen 4.

Within a batch of 51 steps $c$ rises by 34 or less. To keep $c$ within the byte, its magnitude is therefore capped at 63 once per batch, and the excess is kept aside and added back to the magnitude before the next cap ([Lean](../proofs/NistP/Inversion/PackedMore.lean)). Dropping the excess would break the bound. For instance, on P-521 the input $3\cdot2^{498}$ would require [2,071 steps](arguments/divstep-words/out/words.txt).

These two proofs are stated for the signed byte, and the [theorems on the programs](#proofs) are stated for the form in the code, which stores $128-c$ or $127-c$, negates by a complement and reads the carry flag ([table](../code/small/gen/invert52.go)). This form does three steps in 22 instructions. A variant that keeps $128-c$ through two steps and swaps one complement for a negation needs 23 instructions, with at most four operations in each cycle, but none of the code runs it.

</details>

## Step bounds

Constant-time code gives every input an identical number of steps, so the count has to suffice for the slowest input and calls for a proof. For an inversion it suffices to reach $f={\pm1}$. The table lists the proved counts at 384 and 521 bits for odd $f\le2^b$ and $0\le g\le f$, taking the inputs coprime in the columns about $f$.

| rule | $f={\pm1}$ from | $g=0$ from | exact count for $f={\pm1}$ |
|---|---|---|---|
| half-delta | 883 and 1,199 | 885 and 1,201 | 882 and 1,198 |
| period three | 1,014 and 1,377 | 1,016 and 1,379 | between 999 and 1,014; between 1,357 and 1,377 |

Lean's kernel checks the certificates behind the two middle columns. The count 882 in the last column further requires trust in [compiled evaluation](../SOUNDNESS.md#t2-compiled-evaluation) (Lean's `native_decide`). The exact counts are taken over all odd moduli of the given size; the gap for the specific modulus $f=p$ is unresolved.

### Invariant polygons

The pair $(f,g)$ is viewed as a point of the real plane, with the parity of $g$ ignored. In this picture a step is one of three linear maps (halve, add, swap), and the sign of $c$ decides which two are allowed.

Wuille, Maxwell and O'Connor ([safegcd-bounds](https://github.com/sipa/safegcd-bounds)) track the set of all reachable points as one convex hull for each value of $c$, applying the allowed maps one step at a time. The hulls shrink, and the GCD is complete once no integer point with $g\ne0$ is left. Under half-delta this takes 885 steps at 384 bits and 1,201 at 521.

Hvass, Aranha and Spitters ([2021/549](https://eprint.iacr.org/2021/549)) replayed this computation to verify the inversion in a proof assistant, hulls included. Bernstein and coauthors ([EUROCRYPT 2026](https://doi.org/10.1007/978-3-032-25336-1_21), section 4) shorten the check with stable hulls: an invariant checked for one step and extended by induction. We follow their approach for our certificate.

The invariant consists of a fixed polygon $`K_c`$ for each value of the counter and a rate $\rho$. Every allowed map from counter $c$ to counter $c'$ must send $`K_c`$ into $`\rho^{-1}K_{c'}`$. Induction then places $(f,g)$, after $j$ steps, in $`p\,\rho^{-j}K_c`$ for $p$ of any size, and the GCD is complete as soon as that set is too small to contain an unfinished pair of integers.

<img src="../figures/07-polygons.png" width="540" alt="Top: five convex polygons in the plane of f and g, the invariant polygons of the half-delta divstep for counter values minus two to two, tall on the left and flat on the right, with arrows for the three kinds of divstep: halve and add raise the counter by one, swap negates it. The starting segment lies in the middle polygon. Bottom: the middle polygon enlarged, with the three images that map into it, each scaled by 1.351, the contraction rate; their convex hull fills it to its boundary.">

*Figure 7.4. Five of the 17 polygons of the certificate that Lean checks, to scale, with the three images that map into $`K_0`$.*

### Counts

At $\rho=1.351077$, seventeen polygons suffice, one for each $c$ from $-8$ to $8$, with boxes for the larger counters. This rate corresponds to $`1/\log_2\rho=2.304`$ steps per bit. The polygons come from a [floating-point search](../proofs/tools-divstep/README.md), which is not trusted. Lean checks the family in integer arithmetic, without compiled code. For odd $f\le2^b$ and $0\le g\le f$, after $j$ steps ([Lean](../proofs/NistP/Inversion/Count.lean)):

```math
g=0\ \text{ if }\ 56j\ge129b+1,\qquad f={\pm1}\ \text{ if }\ 56j\ge129b-110\ \text{ and }\gcd(f,g)=1 .
```

The bound for $g=0$ at 384 and 521 bits equals the counts of the step-by-step hulls. Bernstein and coauthors give a closed-form bound of the same shape, $(9437b+1)/4096$, and s2n-bignum cites it.

Steps are carried out in full batches, so a bound one step higher can mean one more batch. Seventeen batches of 52 steps come to 884, and 24 batches of 50 or 20 of 60 come to 1,200; each total is one step below the matching hull count, 885 or 1,201. The bound for $f={\pm1}$ lies two steps lower and is met by these totals.

At these two sizes the bounds exceed the exact counts by one step. A backward search using the polygons for pruning shows that $f={\pm1}$ is reached after 882 and 1,198 steps and $g=0$ after 884 and 1,200 ([Lean](../proofs/NistP/Inversion/CountExact.lean) for 521 bits, [Lean°](../proofs/NistP/Inversion/CountExact384.lean) for 384, which trusts compiled evaluation). Any smaller count fails for at least one modulus, as some odd $f$ of that size has a [slow input](../proofs/tools-divstep/slow_inputs.py) left unfinished after that many steps ([Lean](../proofs/NistP/Inversion/CountBelow.lean)).

The same method certifies the period-three rule, using a separate family of polygons for every residue of the step number modulo three ([Lean](../proofs/NistP/Inversion/CountThree.lean)). For every size, $71j\ge188b+1$ implies $g=0$, and $71j\ge188b-196$ implies $f={\pm1}$ for coprime inputs. The second closed form comes to 1,015 steps at 384 bits and to $1377=27\cdot51$ at 521. The tabulated counts 1,014, 1,016 and 1,379 are one step below the closed forms and are checked at those particular sizes. Slow inputs supply the lower ends of the exact counts ([Lean](../proofs/NistP/Inversion/CountBelow.lean)).

### Conditions and limits

Testing cannot confirm these counts. [Random inputs](arguments/divstep-rules/out/facts.txt) reach ${|f|}=1$ after $772\pm5$ half-delta steps on P-384 and $1049\pm6$ on P-521. That is more than twenty standard deviations below the bound, which means that a count that is too small [passes random tests](14-assurance.md#targeted-tests). Even the [slowest inputs found](../code/small/testdata/slow.txt) for these moduli finish tens of steps early, and only the proof justifies the count.

Because ${|f|}=1$ is not preserved from one step to the next, the claim must hold at precisely the count that is run. The theorem covers each count at or above the bound. Code that uses only the sign of $f$ does not map an input equal to the integer $p$ to 0, so such an input must be reduced first. Other inputs need no full reduction. The counts are proved for $0\le g\le f(1+2^{-16})$ ([Lean](../proofs/NistP/Inversion/Count.lean), `Input`), a range that admits any six words on P-384, so a denominator known to be non-zero modulo $p$ could be used without reduction. Centring the input in $[{-p}/2,p/2]$ does not lower the hull bound ([in floating point](arguments/divstep-rules/out/start.txt)).

Stopping at a typical count with a fallback would branch on a secret. To avoid this, every input runs to the bound, and the last batches operate on $g=0$ from a point that depends on the input. Zero operands and repeated words can affect the time of a call on Ice Lake. The rules for [zero operands](13-constant-time.md#mxcsr-dependent-timing) and [repeated words](13-constant-time.md#avoiding-repeated-words) are in chapter 13.

<details><summary>The certificate, other counts and intermediate sizes</summary>

For ${|c|}\le8$ the sets in the certificate are convex polygons symmetric about 0, each one an intersection of strips ${|\lambda f+\mu g|}\le1$; there are 548 strips in total ([data](../proofs/NistP/Inversion/CountDataHalf.lean)). The [checker](../proofs/NistP/Inversion/Hull.lean) pulls every strip of the target back through the map, deriving it from two adjacent strips of the source, and is proved sound ([Lean](../proofs/NistP/Inversion/HullSound.lean)).

If $c>8$, the sets are the boxes ${|f|}\le F\alpha^{c-9}$, ${|g|}\le G\beta^{c-9}$; if $`c<{-8}`$, they are the boxes ${|f|}\le U\beta^{-c-9}$, ${|g|}\le V\alpha^{-c-9}$. The constants are $\alpha=1.35108$ and $\beta=\alpha/2$, and $F,G,U,V$ are approximately 22.30, 0.0322, 0.0436 and 15.08.

Six inequalities, $\rho\le\alpha$, $\rho/2\le\beta$, $\rho G\le U$, $\rho(F+G)/2\le V$, $\rho\beta\le1$ and $\rho\alpha(U+V)/2\le V$, cover every map between boxes. Maps between a polygon and a box go through the same check as maps between polygons.

As soon as $`\min({|x|}/a,{|y|})<\rho^j/p`$ holds for every point $(x,y)$ of every set, there is no longer any pair with ${|f|}\ge a$, ${|g|}\ge1$. If $f$ is odd, $a=3$ yields "$`{|f|}=1`$ or $g=0$", and $a=1$ yields $g=0$.

For other sizes the theorem gives the counts below. At the usual sizes the bound in s2n-bignum matches the row for $g=0$. At 256 bits, some input needs all 590 steps ([Lean](../proofs/NistP/Inversion/CountLower.lean)).

| bits | 128 | 255 | 256 | 384 | 448 | 521 |
|---|---|---|---|---|---|---|
| $f={\pm1}$ from | 293 | 586 | 588 | 883 | 1,031 | 1,199 |
| $g=0$ from | 295 | 588 | 590 | 885 | 1,033 | 1,201 |

For $\delta=1$, polygons bound the number of steps to $g=0$ at 521 bits by 1,474 ([Lean](../proofs/NistP/Inversion/CountOther.lean)). Bernstein and Yang's theorem, which covers a larger set of inputs, gives 1,505. For $f=p$ on P-521, the slowest half-delta input we know has $f\ne{\pm1}$ after 1,141 steps ([Lean](../proofs/NistP/Inversion/CountSlow.lean)). Were the tail for random inputs normal, its $2^{-64}$ point would fall [around 820 steps](arguments/divstep-words/out/words.txt) on P-384 and 1,100 on P-521.

The bound for the period-three rule covers odd $f\le2^b$ with $0\le g\le f$, and covers $g$ slightly larger than $f$ too. Its Lean certificate is made of 57 polygons with 667 strips. Its four upper bounds in the table that opens [this section](#step-bounds) all grow by two steps when ${|g|}\le f$ ([Lean](../proofs/NistP/Inversion/CountThreeSigned.lean)). [Random P-521 inputs](arguments/divstep-rules/out/facts.txt) reach ${|f|}=1$ after $1062\pm9$ steps, while the slowest input known to us for $f=p$ has $f\ne{\pm1}$ after 1,221 ([Lean](../proofs/NistP/Inversion/CountSlow.lean)).

Period-three steps are grouped into batches of $26+25$ steps with IFMA and of 30 steps on AArch64 (the Go implementation uses batches of 48 or 24). Every one of these lengths is a multiple of the period, which allows all batches to run the same code. An [update in double-precision floating point](#interleaving-the-update), which the code does not use, calls for batches of 50, each formed from sixteen periods and two steps with $(s,a)=({-1},0),({+1},1)$. These batches give $f={\pm1}$ from 1,388 steps onward at 521 bits ([Lean](../proofs/NistP/Inversion/CountFifty.lean)).

The polygons also bound ${|g|}$ after each batch, and they bound ${|f|}$ while $g\ne0$. The bound stays at full size for roughly as many steps as there are bits. It then falls by 0.77 bits per step under half-delta ([Lean](../proofs/NistP/Inversion/CountSize.lean)) and by 0.61 under the period-three rule ([Lean](../proofs/NistP/Inversion/CountSizeThree.lean)). Conversely, $d$ and $e$ start small, except in a [division](#affine-conversion-division-and-paired-inversions). A public schedule of word counts is thus able to skip words that are known to be empty ([Lean](../proofs/NistP/Inversion/SizeInverse.lean); the code does not do this).

</details>

## Interleaving the update

After each batch of steps, the matrix is applied to the multi-word values $f,g$ and to the cofactors $d,e$. The steps are bound by latency and leave part of the core idle, so almost all of that work can be hidden. In the backend ifma, the vector instructions lengthen a batch by at most 7%.

The next batch needs only the low words of the new $f$ and $g$, and a small number of word products supply them immediately. The remainder of the update can lag by one batch ([Lean](../proofs/NistP/Inversion/InverseLag.lean)), so between the steps of the current batch we apply the matrix of the previous one. Bernstein and coauthors interleave steps and update in their AVX2 inversion ([EUROCRYPT 2026](https://doi.org/10.1007/978-3-032-25336-1_21), section 5.3; code from 2021). From that work we take the interleaving, the lane assignment and an instruction schedule found by search.

<img src="../figures/07-tail.png" width="540" alt="Top: a row of orange blocks for batches 1, 2, 3 and 20 of divsteps on single words, each with a grey hand-over in the middle and another at the end; of batch 19 only the last hand-over is shown. Below, delayed by one batch, blue blocks for the update of f, g, d, e with the matrices 1, 2, 19 and 20. Orange arrows lead from each matrix down to its update, and blue arrows lead from the updated low words up to the next hand-over. The last update runs below a grey block of steps marked discarded. Bottom: the 651 instructions of one batch in program order, on three interleaved tracks for divsteps, hand-overs and vector instructions; the batch takes 194 cycles, or 180 without the vector instructions.">

*Figure 7.5. A P-384 inversion with the period-three rule, split into 20 batches of 51 divsteps, with the update in 256-bit IFMA. Top: schematic; bottom: the instructions of the loop `Linvert52_pass` in [the shared assembly](../code/small/asm/machine_x86_64.S), timed on Ice Lake. The last update is one more turn of the loop, and the steps of that turn are discarded.*

The update is best placed in vector registers, because in scalar form its multiplications, carries and shifts contend with the steps for ports. Each 256-bit instruction works on four numbers in parallel, with the steps hardly slowed. Moving the update from AVX2 to scalar words makes a half-delta inversion in [the compiled experiment](../bench/ablations/methods/invert-avx2.c) take 4 to 23% longer on the Intel cores and 25 to 34% longer on Zen 4. The loop of Figure 7.5 interleaves 224 vector instructions with 415 scalar instructions and 12 prefetches. The vector instructions lengthen a batch by 7% on Ice Lake, from 180 to 194 cycles.

| cycles, ifma, both curves | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|
| one batch of 51 steps | 194 | 158 | 157 |
| steps and hand-overs only | 180 | 160 | 149 |

The last row is the loop with its vector instructions removed ([measurements](../bench/ablations/results/summary.csv)). The search for the loop's order had the vector instructions in place, so the full batch can be faster than the loop without them.

Vector $i$, held in a register or in memory, consists of limb $i$ of $(f,g,d,e)$; with vectors of two 64-bit lanes, $(f,g)$ and $(d,e)$ take one vector each. Swapping neighbouring lanes pairs $f$ with $g$ and $d$ with $e$, so all four numbers go through one code path. Applying the matrix of $k$ steps involves dividing by $2^k$, and the code adds to each sum the multiple of $p$ that makes it divisible. Only the cofactors, which are defined modulo $p$, need this; for $f$ and $g$ the multiple is zero.

The update should be no wider than the surrounding code on Ice Lake and Cascade Lake. A wide update that comes after scalar code in an isolated call finds its vector unit powered down, and the [warm-up period](11-machine.md#power-down-and-warm-up-of-wide-units) outlasts the inversion. Granite Rapids powers no unit down, but there one 512-bit multiplication among scalar code causes [a halt of 5,400 cycles](../bench/clock/README.md#granite-rapids), which lasts longer than a whole inversion in ifma. In view of both effects, the shared assembly updates in 128 bits in mulx, avx2 and ifma128 and in 256 bits in ifma; it uses 512 bits only for [two inversions at once](#paired-inversions) on AMD's cores.

<details><summary>Limb formats of the update</summary>

*IFMA, 52 bits.* The multiplier is unsigned. [The shared assembly](../code/small/gen/invert52.go) multiplies by $u \bmod 2^{52}$ and, whenever $`u<0`$, subtracts under a mask the other operand shifted up by one limb. The 51-step matrix is doubled. Since an entry may then equal $+2^{52}$ but not $-2^{52}$ ([Lean](../proofs/NistP/Inversion/Matrix.lean)), it is kept negated.

The shared assembly adds the multiple $mM$ of the modulus $M$ with general products, so that one text covers $p$ and $n$ of both curves. The primes allow less. For $p=2^{521}-1$ the multiple is just the low limb $m$: drop that limb and add $m2^{521}$ before the shift. For P-384, $2^{384}-p$ fits in three limbs, and $mp$ then takes only a handful of multiplications by constants. [The experiment](../bench/ablations/methods/invert-ifma.c) runs both. In each batch the cofactors grow by at most the modulus ([Lean](../proofs/NistP/Inversion/Inverse.lean)). The last update needs only the new $d$, from $ud+ve$, and it could skip its carries: adding a multiple of $M$ written with large limbs makes every limb sum positive, sums at limb positions two apart do not overlap, and the even and the odd sums are then added as two numbers in words. The code here does not use this.

A second form needs no mask. For batches of $W$ steps and limbs of $W\le51$ bits it represents an entry $u$ by $2^W\pm u$ and corrects by the sum of the two operands, one limb higher. [The Go implementation](../go/division.go) does this with $W=48$. In the experiment the two forms are within 4% of each other.

*32-bit multiplier, 30 bits.* Scaling the matrix turns the division into dropping whole limbs, with no shifts. For one inner batch per update, as in [avx2 and mulx](../code/small/gen/words_x86.go), the matrix of 27 steps is scaled by $2^3$ and one limb drops. AVX2 has no arithmetic shift of 64 bits, so each sum is raised by a constant that makes it non-negative, reduced by the amount that the carry from below already contributes. For two inner batches, the matrix of 52 steps is scaled by $2^8$ (a matrix of 51 steps by $2^9$), and the division by $2^{60}$ spans two limbs. P-384 then needs 13 limbs of 30 bits rather than 15 limbs of 26 bits. An update in scalar words can scale similarly, to $2^{56}$, and read its words starting at byte 7. The starting value of $e$ cancels any leftover powers of two. Both scalings run in [the experiment](../bench/ablations/methods/invert.h).

A 512-bit register can hold two limbs of each number. The limb products of a batch modulo $p$ drop from 60 to 36 on P-384 and from 74 to 38 on P-521, but they are not what limits the time: [in the experiment](../bench/ablations/methods/invert-ifma.c) the time of the inversion in 512 bits is within 5% of that in 256 bits.

*Scalar words.* s2n-bignum computes a row as ${|u|}a\pm{|v|}b$ with unsigned products and implements the minus sign by complementing the words of $b$. If one sign for $f,d$ and one for $g,e$ are also tracked separately, only one operand is ever complemented ([experiment](../bench/ablations/methods/invert.h)). Portable C and Rust, by contrast, multiply signed words into limbs of 60 bits. For P-521, s2n-bignum does not divide the cofactors at all: as $2^{521}\equiv1$, it starts $e$ at $2^{-1239}$ and lets the powers of two accumulate.

*Double precision, 50 bits* (a format the code does not use). Limbs are held at their weight. Let $x$ be limb $i-1$, below $2^{51}$ times its weight, $u$ a matrix entry and $`C_i=1.5\cdot2^{52+50i}`$. Then $`h=\mathrm{fma}(u,x,C_i)-C_i`$ is $ux$ rounded to a multiple of $2^{50i}$, the weight of the next limb, and $\mathrm{fma}(u,x,{-h})$ is the exact remainder ([test](arguments/divstep-words/out/words.txt)). A call must [set the rounding mode](13-constant-time.md#mxcsr-dependent-timing).

</details>

## Affine conversion, division and paired inversions

Once the update is hidden, the steps and hand-overs make up almost all of the inversion's running time. The remaining savings, all small, lie in the field multiplications before and after it. Signing needs two inversions and can pair them. With IFMA, the two paired inversions cost 1.4 to 1.7 times a single inversion on the three cores.

### Affine conversion

In Jacobian coordinates $x=X/Z^2$ and $y=Y/Z^3$. The standard conversion computes $i=1/Z$ and follows it with four multiplications spread over three rounds, or over two if $i^2$ and $Yi$ are computed first. If $Z^3$ is inverted rather than $Z$, then $x=(XZ)/Z^3$ and $y=Y/Z^3$ take two independent multiplications, [one round](../formulas/catalogue/addition/to-affine-cube-4m1s.formula), at the cost of one extra multiplication overall. Inverting $Z^3$ helps when $Z^3$ is available early or can be computed in idle lanes. The three routines for $[k]G$ with IFMA end this way. After the routine [on P-521 in four lanes](../code/small/gen/join521.go) the program inverts $Z^3$. After the routines [on P-384](../code/small/gen/comb384.go) and [on P-521 in eight lanes](../code/small/gen/wide521.go) it inverts $Z^5=Z^2Z^3$, starting from a state that contains $Z^2$ and $Z^3$ but not $Z$.

The first batch of steps has no earlier update to overlap with, and it needs only the low word of the denominator. A last addition that [computes its denominator first](../formulas/catalogue/addition/add-last-cube-8m2s.formula) lets the first batch run among the multiplications that finish $X$ and $Y$, though the code here does not take this route.

### Division

As with the modular divisions of Takagi and of Chang Shantz ([sources](G-prior-work.md#7-inversion)), the inversion can also divide. Initialising the cofactor $e$ to an arbitrary $w$ instead of 1 gives $w/x$ with no additional work ([Lean](../proofs/NistP/Inversion/InverseDivide.lean)), which lets numerators, scale factors and Montgomery constants be folded into the starting value. A second pair of cofactors in wider lanes gives a second quotient, sufficient for both coordinates of a point, as $XZ/Z^3$ and $Y/Z^3$.

All our inversions fold constants in ([below](#implementation)). With the backend ifma, the bytecode instruction [DIVIDE](../code/small/c/machine.h) also takes its numerator at run time: when a routine computes $[k]P$, ECDH ends with the division $X/Z^2$, and when a routine computes $[k]G$, signing also obtains $x$ by a division. A division costs at most 1% more than an inversion and saves a multiplication and the conversions around it. Key generation needs both coordinates and computes an inversion. The second pair of cofactors runs in [an experiment](../bench/ablations/methods/invert-ifma.c), in which two quotients in 512 bits take at most 4% longer than one quotient in 256 bits.

### Paired inversions

ECDSA signing also needs the inverse of the nonce modulo $n$, independent of the scalar multiplication. That inversion can proceed in parallel with the inversion of $Z$, using the resources that one chain of steps leaves idle. Either two chains share the general-purpose registers, or both inversions, steps included, move into one vector register. There a half-delta step is shared by both and has eight instructions with a critical path of four.

The backend ifma follows the first course, [two chains](../code/small/gen/invert52.go). Signing places its two inversions next to each other, and the interpreter runs them jointly. After a routine, the instruction PAIR does the same with a division modulo $p$. A single vector instruction performs the updates of both. On AMD's cores the eight numbers share 512-bit registers. On Intel's cores, where that width would lower the clock, $f$ and $g$ of both inversions are held in 256-bit registers and the cofactors are kept in memory. On these cores the number of instructions determines the time, so P-384 has its own text, with eight limbs rather than the eleven of a single inversion. The other backends and the Go implementation run their inversions in sequence.

| thousand cycles, P-384 and P-521 | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|
| one inversion | 4.2, 5.6 | 3.4, 4.5 | 3.4, 4.5 |
| a pair, update in 256 bits | 6.7, 9.3 | 5.0, 7.1 | 5.0, 6.7 |
| a pair, update in 512 bits | 6.5, 8.6 | 5.3, 7.1 | 4.7, 6.2 |

Each pair inverts modulo $p$ and modulo $n$, whereas the lone inversion works modulo $p$. Core cycles do not reflect the lower clock of Intel's cores at 512 bits ([measurements](../bench/ablations/results/summary.csv)). A single period-three inversion leaves little time idle, which limits the gain.

Steps in vector lanes run in the [compiled experiment](../bench/ablations/methods/README.md). It has no searched schedule, so the table gives the cost of a pair in units of a single half-delta inversion with the same update in the same experiment. With [an update in scalar words](../bench/ablations/methods/invert-avx2.c), two chains cost about as much as two inversions in succession. With [an update in IFMA](../bench/ablations/methods/invert-ifma.c), the lanes do best on the Intel cores, and on Zen 5 they do worse than two chains. The form in the last row runs period-three steps, three cycles deep.

| update | steps of the pair | cost in inversions |
|---|---|---|
| IFMA | two chains | 1.6 to 1.9 on the three cores |
| IFMA | 32-bit lanes, 256 bits | 1.2 to 1.3 / 1.4 to 1.5 / 1.7 to 1.8; Zen 5: 2.2 to 2.3 |
| scalar words | two chains | 1.9 to 2.2 |
| scalar words | 32-bit lanes | Intel cores: 1.3 to 1.5 in 256 bits, 1.5 to 1.7 in 128 bits |
| scalar words | 64-bit lanes, period three | Intel cores: 1.6 to 2.1 on P-384, 1.7 to 2.1 on P-521; Zen 3 to Zen 5: 1.1 to 1.5 and 1.2 to 1.5 |

<details><summary>The step in vector lanes</summary>

Four 32-bit lanes serve one inversion and hold the low bits and a full row of the matrix. The 128-bit form holds one column and does its updates in scalar words. The steps are half-delta steps, in inner batches of 25. $A=(64f,u,0,v)$ and $B=(128g,2q,0,2r)$ are distributed across the lanes, and each lane holds $z=2c+1$. The values $f,g$ are residues modulo $2^{25}$ in $[{-2^{24}},2^{24})$. The entries begin as $2^{25}$ times the identity matrix and finish as the matrix of the inner batch. $\mathrm{sign}(a,b)$, as computed by `vpsignd`, is $-a$, $0$ or $a$ according as $b$ is negative, zero or positive. The listing is [tested against the rule](arguments/divstep-words/words.py).

```
m = low byte of B, moved to the top of every lane      (negative or 0)
w = sign(z, m)                                         (negative just for a swap)
B' = (B >> 1) + sign(A, w)    A' = w < 0 ? B >> 1 : A    z' = max(z, w) + 2, unsigned
```

</details>

## Legendre symbol

The divsteps that invert an input determine its Legendre symbol as well. The method suits our packed words and is proved in Lean (on 64-bit words for half-delta only), but the code does not implement it.

[ECDH from the *x*-coordinate](04-variable-base.md#ecdh-from-the-x-coordinate) needs the quadratic character of its final denominator, which separates points on the curve from points on the twist. Jacobi symbols are computed by the same operations as GCDs. Hamburg ([2021/1271](https://eprint.iacr.org/2021/1271)) described how divsteps produce the symbol, and a formal verification of the method is due to Aranha, Hvass, Spitters and Tibouchi ([2023/1261](https://eprint.iacr.org/2023/1261)).

Through reciprocity, each half-delta step multiplies the symbol $(g/{|f|})$ by a sign, and these signs multiply together to give the result. The sign is a function of the low bits of $f$, found in the packed word $A$ (Figure 7.2), and of whether a swap turns a positive $f$ negative, a fact the low bits leave undetermined.

The marker fills this gap. Think of $(f,g)$ as a vector rotated about the origin by the steps, and of the marker as another vector, $(0,1)$, to which those maps also apply. Halve, add and swap, all of positive determinant, preserve the cyclic order of vectors. It follows that the first component of the marker changes sign as often as the true $f$ does, save for a correction at the ends of an inner batch; only the parity of this count is needed. The high bits of $A$ carry this component, and the top bit of $A$ is its sign.

Given one matrix column in the words, the method takes a simple form: the word $A$ from each step is saved, and vector exclusive-ors combine the saved words outside the critical path.

A square root can be checked cheaply, but a symbol cannot, and for its correctness we depend on the [proof in Lean](../proofs/NistP/Inversion/SymbolTen.lean). It is stated for the saved words of the ten-instruction step, grouped as 17 batches of $26+26$ steps and 24 batches of $25+25$ steps. Some inputs of the statement are taken from exact values instead of words: the starts of the inner batches and the signs of $f$ between batches come from the multi-word values, the sign of the entry $v$ comes from the exact matrix of each batch, and the valid low bits for the last words of an inner batch are computed over the integers from those starts.

<details><summary>The sign of a step, and variants</summary>

A swap is a clockwise quarter turn, $(f,g)\mapsto(g,{-f})$, with an add after it; halve and add do not alter $f$. Write $`(f)_j`$ for bit $j$ of $f$ in two's complement, and define $\sigma(f)=1$ for $`f<0`$ and 0 otherwise. Every kind of half-delta step satisfies $(g/{|f|})=({-1})^t(g'/{|f'|})$ ([Lean](../proofs/NistP/Inversion/Symbol.lean)) with

$`\displaystyle t=(f')_1+(f')_2+(f')_1\bigl(1+(f)_1\bigr)+\sigma(f')\bigl(1+\sigma(f)\bigr) \bmod 2 .`$

For $`0<x<p`$ the last step leaves ${|f|}=1$, and $(x/p)$ is $-1$ to the power of the sum of all $t$. Inside an inner batch, denote by $N(w)$ the count of swaps that take the first component of $w$ from $+$ to $-$. Take $\alpha,\beta$ to be $\sigma(f)$ before and after the inner batch, and $\kappa$ to be the sign bit of the last word $A$. In this notation, Theorem 1 of Hamburg reads $N(f,g)=N(\text{word})+(\beta+\kappa)(\beta+\alpha)$ modulo 2, where $N(\text{word})$ is this count for the packed word $A$, read from its top bit. The same argument combines the two inner batches within a batch ([Lean](../proofs/NistP/Inversion/SymbolSigns.lean)).

Expressed on words, the method accumulates $`A_i\wedge\neg A_{i-1}`$ (bits 63 and 7) and $`A_i`$ (bits 7 and 8). In the last two words of an inner batch the low bits are invalid; valid ones are taken from the start of the next inner batch ([Lean](../proofs/NistP/Inversion/SymbolWords.lean)).

Under the period-three rule the swap with $s={+1}$ has a negative determinant, and both statements change accordingly ([written proof](arguments/divstep-rules/README.md#the-symbol-under-the-period-three-rule)). The Lean proof goes down to the packed values and covers every rule that halves once per step and swaps by the counter, with signs and increments (0 or 1) fixed by the step number ([Lean](../proofs/NistP/Inversion/SymbolPublic.lean)). The proof of the accumulation in 64-bit words is limited to half-delta.

Public inputs can use the method of libsecp256k1: its steps keep $f$ and $g$ positive, and there is a fallback because no bound is known.

</details>

## Square roots and public values

Square roots remain chains of squarings. Inverting a public value can be quicker than inverting a secret one, through an early exit or a checked candidate.

Both primes are 3 modulo 4, and for such primes a square root is the power $(p+1)/4$: a chain of dependent squarings for which a GCD is no substitute. The exponent for P-521 is $2^{519}$, or 519 squarings. The root on P-384 comes to 381 squarings and 13 more multiplications, arranged in a chain derived from Brian Smith's inversion chain in AWS-LC. The exponents and costs of both chains are proved ([Lean](../proofs/NistP/Field/Chain.lean)). The further call [`fastp_decompress`](../code/small/C.md#further-calls) computes its roots with such chains (on P-384 with [a variant](../code/small/c/public.h) that has two more squarings) and runs up to 16 of them in parallel.

We know of no shortcut, so in this case a squaring optimized for latency pays in full. In chapter 8 we [interleave two roots and merge an inversion into a root](08-verification.md#point-decompression), and [omit rare carries](08-verification.md#fast-path-and-complete-path).

When the value to invert is public, the loop can stop as soon as $g=0$. For [random inputs](arguments/divstep-words/out/words.txt) the early exit spares one or two of 17 batches of 52 steps on P-384 and two or three of 24 batches of 50 on P-521 with half-delta. The period-three rule, with a bound further from the typical count, skips four of 20 and five or six of 27. The measured saving from the exit is 18 to 24% of an inversion in ifma, 11 to 14% in mulx and 9 to 12% in portable C ([measurements](../bench/ablations/results/summary.csv)).

A public value can also be inverted by computing a candidate and checking it. A binary GCD on the top and bottom 64 bits, after Pornin ([2020/972](https://eprint.iacr.org/2020/972)), can afford an occasional wrong approximate comparison, because one multiplication checks the result and, if the check fails, the answer is taken from the constant-time inversion ([Lean](../proofs/NistP/Inversion/Vartime.lean)). As long as the two numbers remain positive, a condition that a wrong comparison can break, the cofactors are between 0 and the modulus and never need to be reduced.

[An experiment](../bench/ablations/divsteps/checked.h) carries this out in C. With the check, it takes 0.5 to 0.6 of the time of portable divsteps with the early exit, 0.8 to 1.0 of the time of mulx and 1.4 to 1.7 times the time of ifma. It refuses about one random candidate in 100,000 ([measurements](../bench/ablations/divsteps/README.md#a-checked-candidate)). The same check can be applied to an inverse from [a shortened run of divsteps](08-verification.md#variable-time-double-scalar-multiplication). For public values the main calls use the early exit at $g=0$ instead.

## Alternatives

Our implementations use none of the ideas in the table to invert a secret value. The table judges each idea by the operations counted in [listings](arguments/divstep-rules/README.md#listings) of the steps, with half-delta as the reference at 2.30 steps per bit, ten instructions and three cycles per step. Several of these rules are pictured in Figure 7.3.

| idea | drawback | might win if |
|---|---|---|
| Fermat inversion | one dependent squaring per bit, in a serial chain | the power has to be computed in any case, as for a root |
| Pornin's constant-time binary GCD | 2.0 steps per bit, each of them longer | leading-zero counts and long shifts are inexpensive |
| [comparing sizes inside the packed words](arguments/divstep-words/README.md#steps-that-compare-sizes) | 2.0 steps per bit at seven instructions and three cycles, but inner batches of at most 13 steps, and hand-overs that have to find new top bits | the hand-over, which we have neither listed nor timed, takes less than [9.3 cycles](arguments/divstep-rules/out/sizes.txt); by dependency loops period three stays ahead |
| two steps fused into one | we know no form shorter than two steps in sequence, 20 instructions and six cycles | other reasons already make the steps long, as in vector lanes |
| [radix 4 with a forced sign](arguments/divstep-words/README.md#radix-4-in-17-instructions) | 1.56 steps per bit (hulls in floating point), each of 17 instructions and five cycles | it is the mean that matters ([1.04](arguments/divstep-rules/out/facts.txt) on random inputs), and not the worst case |
| a second halving when $g$ is even | 2.0 steps per bit (hulls in floating point), but 15 instructions, seven cycles, a variable shift and inner batches of 13 steps | the steps are long for other reasons anyway |
| a half-GCD, then an inversion of half the size | by our estimate, no fewer sequential steps | none known |
| running the steps of one inversion in vector registers | dependency loops of four cycles with half-delta in the form above, [three](../bench/ablations/methods/invert-avx2.c) with the period-three rule | two inversions share the registers, [as above](#paired-inversions) |
| starting a batch on the 12 valid bits left in a 64-bit window, and refilling it late | more work to do during the steps | the bottleneck is the hand-overs and not the ports |
| no counter, or a typical count, with a fallback | branching on a secret | a probabilistic guarantee is enough: it saves 7 to 8% of the half-delta steps at $2^{-64}$, assuming a normal tail |
| blinding, $1/z=b(zb)^{-1}$ in variable time | branching on data derived from a secret | the model permits blinding ([chapter 15](15-worth.md#cost-of-the-default-guarantees)) |

## Implementation

All our implementations compute inverses modulo $p$ and modulo $n$ of secret values with a fixed number of divsteps, in integer arithmetic. Their rule, batch length and update format differ.

The C and Rust implementations have portable code and four handlers for the bytecode instruction INVERT, two of them with IFMA, one for other x86-64 cores and one for AArch64. The Go implementation has portable code and assembly for IFMA, AVX2 and NEON. Each of these works with both curves and both moduli, on every core that runs it. The period-three rule stores its [counter in a byte](#divsteps-with-public-signs) on x86-64.

| C and Rust | rule, instructions | batch | update | steps, P-384 and P-521 |
|---|---|---|---|---|
| [ifma, ifma128](../code/small/gen/invert52.go) | period three, 22 per three steps | $26+25$ | 11 limbs of 52 bits | 1,020 and 1,377 |
| [avx2, mulx](../code/small/gen/words_x86.go) | half-delta, 10 | 27 | 14 or 18 limbs of 30 bits | 918 and 1,215 |
| [neon, sve, words](../code/small/gen/a64invert.go) | period three, 7 | 30 | 14 or 18 limbs of 30 bits | 1,020 and 1,380 |
| [portable](../code/small/c/modulus.c) | half-delta, 12 operations | $30+30$ | 7 or 9 limbs of 60 bits | 900 and 1,200 |

| Go implementation | rule, instructions | batch | update | steps, P-384 and P-521 |
|---|---|---|---|---|
| [IFMA](../go/_asm/inverse.go) | period three, 22 per three steps | $24+24$ | 11 limbs of 48 bits and a sign | 1,056 and 1,392 |
| [AVX2](../go/_asm/avx2_inverse.go) | period three, 22 and a copy per three steps | 24 | 18 limbs of 30 bits and a sign | 1,032 and 1,392 |
| [arm64](../go/invert_arm64.s) | half-delta, 10 | 30 | 18 limbs of 30 bits | 900 and 1,200 |
| [portable](../go/modulus.go) | half-delta, 12 operations | $30+30$ | 7 or 9 limbs of 60 bits | 900 and 1,200 |

These counts match the [bounds](#step-bounds) for $f={\pm1}$ rounded up to full batches. For half-delta the bound is first rounded up to a multiple of 60; avx2 and mulx round it up again, to batches of 27. The update lags, so the shared assembly and Go's arm64 assembly go through one or two extra batches alongside the last updates and discard the matrices of those batches (a pair runs its last update without steps). The Go implementation computes its period-three counts with the [closed form](#counts), which gives 1,015 and 1,377.

All the assembly places $f,g,d,e$ in adjacent vector lanes and interleaves the update with the steps of the following batch; the Go code on amd64 updates three of the limbs outside the step loop. The lanes are 64 bits wide on x86-64, [in registers of 128 or 256 bits](#interleaving-the-update) (in Go, registers of 256 bits) regardless of the width of the field arithmetic, and 32 bits wide on AArch64.

The portable code updates between batches; compiled code can also place the update between the steps, a limb at a time, and [the experiment](../bench/ablations/methods/invert.h) does so. Code with only one inner batch per update computes no matrix product: it scales the matrix to the limb size, by $2^3$ for 27 steps and by $2^6$ for 24 steps, and 30 steps need no scaling.

The IFMA handler uses the [52-bit form](#interleaving-the-update), with the matrix doubled and negated and its signs carried in masks. It unrolls a full batch and, in ifma, leaves all limbs in registers, while in ifma128 it places $d$ and $e$ in memory. One generator writes these two texts and the three texts for [pairs](#paired-inversions). Each text has one stored order for all cores. For ifma the stored order takes longer than the best order found on the core itself, by 1% on the Intel cores and by 10% on Zen 4.

Go's IFMA assembly implements the same rule in less code. Each turn of its loop does six steps and updates one limb, kept in memory ([layout](../go/division.go)).

On AArch64 a period-three step takes seven instructions. It forms both candidates for the next $g$ before the parity is known. A conditional comparison turns parity and counter into the swap condition, and conditional selects finish the step, one of them with negation, increment or complement. The register of $g$ holds $4g$ before even steps and $2g$ before odd steps. Odd steps add $\pm2f$ to it without halving first; the halving then adds nothing to the longest dependency loop, five instructions for two steps. The limbs of $f,g,d,e$ stay in registers. A half-delta step on the words of the portable step takes nine instructions. Go's arm64 assembly forms both candidates for the next counter simultaneously. This adds a tenth instruction and shortens the dependency loop through the counter from three instructions to two.

In the AArch64 and portable code, limbs in memory are stored under an alternating-bit mask, with every other bit flipped, to prevent a prefetcher from taking a small limb for an address ([chapter 13](13-constant-time.md#data-dependent-prefetchers)).

For public values, INVERT and Go's inversions exit the loop as soon as an update leaves $g=0$. Divisions and pairs, which handle secrets, run the full count. The starting value of $e$ [carries the constants](#division): modulo $n$ the result is $R/(2x)$, where $R$ is the Montgomery radix. Signing retains half the nonce, $k/2$, which [the comb for $G$](05-fixed-base.md#c-rust-and-go-implementations) doubles (a routine takes $k$ itself). The inversion turns $k/2$ into $R/k$, and one Montgomery multiplication completes the signature.

In the shared method, points carry $Z^2$ and $Z^3$ but not $Z$. ECDH and signing need $x$ alone, [invert the square](../code/small/c/curve.c) and end with one multiplication. Key generation and the tables stored for later calls [invert the cube](../code/small/c/comb.c) and recover $1/Z$ from the result, with three dependent multiplications after the inversion. The routines without IFMA return Jacobian coordinates, and the program inverts $Z$. In key generation, signing and ECDH, a routine with IFMA is followed by [one round or a division](#affine-conversion-division-and-paired-inversions). The further calls for eight keys or signatures [share one inversion](../code/small/c/public.h) for each modulus.

The table gives thousands of cycles for one inversion modulo $p$ in a chain of ten, on P-384 and P-521 ([measurements](../bench/ablations/results/summary.csv), rows `divsteps`). The last row is s2n-bignum's half-delta inversion in AWS-LC, which does its update in words. The benchmark program times it in a chain of ten with one addition each ([`fe_inv`](../bench/results/headline.csv)).

| inversion | Ice Lake | Granite Rapids | Zen 4 |
|---|--:|--:|--:|
| ifma | 4.2, 5.6 | 3.4, 4.5 | 3.4, 4.5 |
| ifma128 | 4.7, 6.1 | 3.9, 5.2 | 3.6, 4.8 |
| avx2, mulx | 7.2, 10.1 | 5.9, 8.2 | 5.2, 7.1 |
| portable | 9.4, 13.5 | 8.1, 11.4 | 8.8, 12.7 |
| AWS-LC | 7.4, 10.9 | 7.4, 11.0 | 6.6, 9.8 |

The handler of avx2 and mulx is a short loop that works in 128 bits, and this makes it slower when calls run back to back. The compiled experiment has a text for each modulus, unrolls batches of 52 or 50 steps and does the update in 256 bits, and it needs 14 to 25% fewer cycles than the handler on the three cores ([rows `update`](../bench/ablations/results/summary.csv)).

### Proofs

The method has a Lean proof from the standard axioms that covers everything from [the rules](../proofs/NistP/Inversion/DivstepLemmas.lean) to the inverse. Among its listed theorems, only three, on the exact counts at 384 bits, trust compiled evaluation ([list](../proofs/theorems/Inversion.md)). The theorems about the programs are valid in our models of the processors and of the source text. [SOUNDNESS.md](../SOUNDNESS.md) gives their basis and [their limitations](../SOUNDNESS.md#limitations).

- The C and Rust implementations, in Lean: the two exits, at the full count and at $g=0$, in the shared assembly ([ifma and ifma128](../proofs/NistP/Small/X86/Invert52.lean), [avx2 and mulx](../proofs/NistP/Small/X86/Invert.lean), AArch64 for [P-384](../proofs/NistP/Small/A64/Numbers384.lean) and [P-521](../proofs/NistP/Small/A64/Numbers521.lean)), [divisions in 256 bits and pairs in 256 and 512 bits](../proofs/NistP/Small/X86/InvertPair.lean), as part of the theorems on whole calls, and the portable code ([list](../proofs/NistP/Small/README.md)). The roots of `fastp_decompress` are [also proved](../proofs/NistP/Small/Extra/Lift.lean), in [the listed cases](../proofs/NistP/Small/README.md#further-calls). The experiments are tested.
- The Go implementation, in Lean: the Go code of the four inversions as source text and the assembly of the three that have any as linked bytes, including both exits; the interface by which the Go code calls the assembly is [in part trusted](../SOUNDNESS.md#t12-interface-between-layers-in-the-go-implementation) ([list](../proofs/NistP/GoSmall/README.md)).
