# 9. Field arithmetic in scalar code

This chapter covers multiplication in the fields of P-384 and P-521 with a 64-bit scalar multiplier, on x86-64 and 64-bit Arm. Each prime calls for its own design. For P-521 a multiplication is [limited](#representations-and-bottlenecks) by its total work, and for P-384 by its carries (counting operations on Ice Lake).

- P-521 is represented with nine 58-bit limbs, which leaves some bits spare in every word. Multiplication modulo $p$ amounts to a [Toeplitz matrix-vector product](#toeplitz-multiplication-for-p-521) with the reduction already built in. It can be computed with 54 word products rather than 81. In a dependent chain, schoolbook multiplication is slower by a factor of 1.21 to 1.28. The additions and carries surrounding the word products can be [moved to vector instructions](#vector-assisted-multiplication-for-p-521).
- P-384 fills all the bits of six words. We keep the full 36 word products, [reduce them by two multiplication-free folds](#reduction-for-p-384) (a fold swaps the high part of a value for a shorter multiple of it, congruent modulo $p$), let multiplications [share reductions](#lazy-reduction), and overlap a reduction with the next independent multiplication. A doubling is slower by a factor of 1.13 to 1.19 with Montgomery reduction, and of 1.13 to 1.18 with a reduction after every multiplication.
- The shared assembly of our [C and Rust implementations](../code/small/README.md) implements these designs in its [backends](01-problem.md#multipliers-and-backends) for scalar multipliers and in [seven routines](#routines), each a whole scalar multiplication. Its multiplication, timed in isolation in a dependent chain on Ice Lake, takes 93 cycles on P-384 and 117 on P-521, and [s2n-bignum's multiplication](#comparison-with-s2n-bignum) takes 129 cycles on P-384 and 141 on P-521. Our P-521 multiplication leaves limbs slightly above their widths. On P-521 s2n-bignum squares faster in a dependent chain.
- For ECDH on Ice Lake, [portable C](#compiled-c-and-rust) takes roughly 1.5 times as long as the backend mulx, scalar assembly that runs the same method. On [64-bit Arm](#64-bit-arm) most choices stay the same. The slow multiplier of Neoverse N1 favours fewer word products even for P-384, and with eight limbs of 48 bits NEON can take on part of the work on that curve as well.

The ratios in the first two items were measured on Ice Lake, Granite Rapids and Zen 4 with [test kernels](#further-reductions-in-the-number-of-word-products), call-free loops that a dedicated generator writes for these comparisons, all scheduled with equal search effort. Most of these methods rely on [bounds on limbs](#magnitudes) or [classes of operands](#operand-classes), which distinguish, say, canonical values below $p$ from arbitrary six-word values. Code adopting them must maintain these conditions, and random tests can miss a violation.

Most methods here are known or are variants of known ones ([appendix G](G-prior-work.md#9-field-arithmetic-in-scalar-code)). One result is not specific to these curves. Modulo $`2^{521}-1`$ the usual [mixed radix](#mixed-radix-representations-of-p-521), with evenly spaced limbs, is a fixed radix with its limbs permuted, so the Toeplitz structure also holds for other numbers of limbs. The same is true modulo any $`2^N-1`$ for a number of limbs coprime to $N$. As in [chapter 1](01-problem.md#notation-and-conventions), a link labelled Lean points to a theorem that Lean's kernel accepts using only the standard axioms. The theorems on rings, products, carries, bounds and folds are about the methods; those about the code are linked [at the end](#proofs).

## Representations and bottlenecks

Counting operations on Ice Lake, carries are the bottleneck for a P-384 multiplication and total work for a P-521 one. Hence a technique that replaces multiplications with additions can help on P-521 yet hurt on P-384. For each curve, this dictates the choice of limbs, of multiplication algorithm and of [doubling formula](02-doubling.md#comparison-and-measurements).

Work is counted in word products. In a word product, two 64-bit words are multiplied to 128 bits and the result is accumulated by two additions, the second with carry.

P-384 has six saturated limbs. A multiplication takes just 36 word products, yet each addition is a carry chain. P-521 has nine unsaturated limbs of 58 bits, and six bits of each word are spare. Schoolbook multiplication takes 81 word products. However, the addition of elements is limbwise and carry-free, and the nine word products of equal weight add up to a column that fits in 128 bits.

An Ice Lake core issues five micro-operations per cycle. It executes integer instructions on four ports. One of them multiplies and two can add with carry. Figure 9.1 shows how heavily three multiplications, including their reduction, load these resources. The first is the multiplication that the [routines for P-384](../code/small/gen/words384x.go) call. The other two, both for P-521, have 54 word products each: a [test kernel](../bench/ablations/scalar/README.md) in general registers, which the next section describes, and the [vector-assisted](#vector-assisted-multiplication-for-p-521) multiplication of the backend mulx.

<img src="../figures/09-ports.png" width="540" alt="Bar chart of busy cycles per execution resource for one field multiplication with mulx on Ice Lake, by operation count. P-384: multiplier port 42, two carry ports 57, all four ports 53, issue at 5 per cycle 46, measured 75. P-521 in general registers: 63, 36, 77, 78, measured 91. P-521 with sums in vector registers: 54, 20, 63, 69, measured 84.">

*Figure 9.1. Busy cycles of each resource of an Ice Lake core during one field multiplication, estimated from operation counts (bars, [ports.csv](../bench/results/tuning/ports.csv)) and measured on independent operands (lines; [routines.csv](../bench/ablations/results/ice-lake/routines.csv), and ports.csv for the test kernel, whose schedule was searched for this core).*

For P-384 the two carry ports are narrowly the busiest resource, and the multiplier port is the least loaded. Removing word products eases the multiplier and adds load on the carry ports. For P-521 the limit is total work, meaning the load on all four ports and on the issue slots. Each word product occupies two of those slots for its multiplication and two more for its additions.

## Toeplitz multiplication for P-521

With nine 58-bit limbs, multiplication modulo $p$ is a Toeplitz matrix-vector product, and no separate reduction is needed. Among the forms in our test kernels on Ice Lake, Granite Rapids and Zen 4, the fastest in a dependent chain is a three-way split of the matrix that uses 54 word products.

Elements take the form $`a=a_0+a_1t+\dots+a_8t^8`$ with $`t=2^{58}`$; the top limb has 57 bits. Because nine 58-bit limbs span one bit more than the prime $`p=2^{521}-1`$, $`t^9=2^{522}=2`$ modulo $p$. Any word product of weight $`t^9`$ or more is doubled and added to a low column, and reduction needs no step of its own. Take the smaller analogue with three limbs and $`u^3=2`$. The columns $`c_k`$ of $ab$ are

```math
\begin{pmatrix}c_0\\ c_1\\ c_2\end{pmatrix}=\begin{pmatrix}a_0&2a_2&2a_1\\ a_1&a_0&2a_2\\ a_2&a_1&a_0\end{pmatrix}\begin{pmatrix}b_0\\ b_1\\ b_2\end{pmatrix}.
```

For nine limbs, multiplying by $a$ modulo $p$ amounts to applying the Toeplitz matrix whose entry in row $k$ and column $j$ is $`a_{k-j}`$ on and below the diagonal and $`2a_{k-j+9}`$ above it ([Lean](../proofs/NistP/Field/Products.lean)). Whatever fast method computes a Toeplitz matrix-vector product thus does the multiplication and the reduction together.

### Three-way splitting

Splitting the matrix into three by three blocks leaves six block products, each made of nine word products. That is 54 in total with the reduction included, compared with 81 ([Lean](../proofs/NistP/Field/Counts.lean)). When the multiplications form a dependent chain, schoolbook multiplication runs slower by a factor of between 1.21 and 1.28 ([ratios](../bench/results/ratios-more.txt)). The method is due to Ali and Cenk ([2016/138](https://eprint.iacr.org/2016/138)), building on work by Fan and Hasan.

A Toeplitz matrix is symmetric about its anti-diagonal, and mirrored entries can share a product. Take the 2 × 2 matrix with rows $`(\alpha,\beta)`$ and $`(\gamma,\alpha)`$. Its two outputs are $`(\alpha+\beta)x_1+\alpha(x_0-x_1)`$ and $`(\gamma+\alpha)x_0-\alpha(x_0-x_1)`$, and they cost three products rather than four.

The 9 × 9 matrix is cut into 3 × 3 blocks $`T_{-2},\dots,T_2`$, and the other operand into three-limb pieces $`x_0,x_1,x_2`$. Each block row multiplies the sum of its three blocks by the piece of $x$ that goes with the block lying on the anti-diagonal. It then applies corrections for the other two blocks. The first row becomes

```math
T_0x_0+T_{-1}x_1+T_{-2}x_2=(T_0+T_{-1}+T_{-2})x_2+T_0(x_0-x_2)+T_{-1}(x_1-x_2).
```

Blocks mirrored across the anti-diagonal need the same correction, with opposite signs. For instance, the $`T_0`$ at the top left adds $`T_0(x_0-x_2)`$, and the $`T_0`$ at the bottom right subtracts it. In total, the six blocks off the anti-diagonal require three corrections: $`A=T_{-1}(x_1-x_2)`$, $`B=T_0(x_0-x_2)`$ and $`C=T_1(x_0-x_1)`$. With $`S_i`$ denoting the sum of the three blocks of row $`i`$ multiplied by $`x_{2-i}`$, the three block rows are $`B+A+S_0`$, $`C+S_1-A`$ and $`S_2-C-B`$ ([Lean](../proofs/NistP/Field/Products.lean)). The additional sums and differences [stay within the spare bits](#magnitudes).

<img src="../figures/09-toeplitz.png" width="540" alt="Top left: a Toeplitz matrix-vector product for P-521, drawn as a 9 by 9 matrix of word products in three by three blocks T0, T-1, T-2; T1, T0, T-1; T2, T1, T0, with blocks that mirror each other across the anti-diagonal in the same colour, 81 word products in all. Top right: only six block products are computed instead of nine, A, B, C and S0, S1, S2, 54 word products; the three mirrored places reuse A, B and C with a minus sign. Bottom: biased limbs, nine bars showing limbs of p at heights 3, 3, 3, 2, 2, 2, 1, 1, one half, in units of 2^58, with the range of a limb stacked on each, so that the three blocks occupy separate levels and adding p keeps the differences non-negative.">

*Figure 9.2. Multiplication by $a$ split into blocks, the six block products computed, and the limbs of the multiple of $p$ that keeps the differences non-negative.*

The *matrix operand* is 22 words derived from $a$, which can be kept and reused in later multiplications by $a$. Index the diagonals by $l$, row minus column. They are $`d_l=a_l`$ for $`l\ge0`$ and $`2a_{9+l}`$ for $`l<0`$. Of the 22 words, eleven are the $`d_l`$, filling $`T_{-1},T_0,T_1`$. The other eleven are the $`w_l=d_{l-3}+d_l+d_{l+3}`$, filling the sums of blocks, for $`l={-5},\dots,5`$. Because $`w_{l}=w_{l+3}+a_{l+6}`$ for $`l<3`$ ([Lean](../proofs/NistP/Field/ScalarMore.lean)), eight of the sums are obtained with one addition apiece. The other operand $x$, the *vector operand*, requires nine differences, three limbs for each of $A$, $B$ and $C$.

Because sixteen registers cannot hold all the blocks, $A$, $B$ and $C$ are stored. Each output column is formed from its three word products, two stored terms and a carry. This needs no more than one live 128-bit sum. Code that finishes one block row at a time keeps three live sums, one per column. A [test kernel](../bench/ablations/methods/p521_columns.c) in C implements both orders and also the order of the C implementation, which forms all nine columns before it carries. Compiled with gcc, the three orders are within 3% of each other on eight cores; compiled with clang, the two that finish early take 0.88 to 1.07 of the time ([results](../bench/ablations/results), methods.csv).

### Unsigned differences

A difference such as $`x_0-x_2`$ may have negative limbs, and signed multiplication is awkward on x86-64 because it requires `imul`, which writes two fixed registers and the flags, whereas the unsigned instruction `mulx` writes any two registers and leaves the flags untouched. When the limbs of $x$ are biased by a suitable multiple of $p$, every difference stays non-negative and signed multiplication is not needed. The limbs of this multiple decrease from each block to the next by the range of one limb, as the lower part of Figure 9.2 shows.

Such a multiple exists for any choice of heights $`s_i`$, the approximate sizes of its limbs in units of $`2^{58}`$. Limb $i$ receives the bias $`s_i2^{58}-s_{i-1}`$ and limb 0 receives $`s_02^{58}-2s_8`$. The sum telescopes to $`2s_8p`$, which leaves the residue unchanged ([Lean](../proofs/NistP/Field/Carry.lean)). When the limbs lie within their widths, the heights $`s=(3,3,3,2,2,2,1,1,\tfrac12)`$ are sufficient, because with them no biased limb falls below the limb three places above it ([Lean](../proofs/NistP/Field/Variants.lean)). Looser limbs require larger steps. Often the constant adds no overhead, since it can replace the bias of an earlier subtraction.

The portable multiplications of the C, Rust and [Go](../go/README.md) implementations apply this bias to nine limbs, and the vector code applies it to [eleven](10-field-vector.md#unsigned-differences). The code in [C](../code/small/c/p521.c), Rust and [Go](../go/p521.go) gives the limbs of the three blocks the heights 17, 9 and 1. This adds $2p$ and allows an operand to be an uncarried sum of as many as seven elements.

### Further reductions in the number of word products

There are forms with 45 and with 36 word products, but on Ice Lake, Granite Rapids and Zen 4 they run slower than the form with 54. On the Arm cores measured, the form with 36 is at least as fast, and much faster on cores with a slow multiplier; it gains more when an operand is shared.

Over $n$ pieces, the same sharing needs $n(n+1)/2$ products, which is 45 for nine single limbs ([Lean](../proofs/NistP/Field/ScalarMore.lean)). The symmetric form of Granger and Scott ([2014/852](https://eprint.iacr.org/2014/852)), $`a_ib_j+a_jb_i=a_ib_i+a_jb_j-(a_i-a_j)(b_i-b_j)`$, also needs 45 word products and introduces two new differences per pair. A further three-way split of each block ([Lean](../proofs/NistP/Field/Variants.lean)) reduces the count to 36 ([Lean](../proofs/NistP/Field/Counts.lean)). Ali and Cenk describe this nested form as well, and Cenk et al. ([2026/588](https://eprint.iacr.org/2026/588)) choose limb counts for such compositions on other primes.

The figures in the table are cycles per multiplication in a dependent chain, measured in test kernels. The kernels come from [one generator](../bench/ablations/scalar); repeated searches come out a few percent apart ([results](../bench/ablations/results)). The 54 column holds the better of signed and unsigned differences, and the 45 column holds the symmetric form.

| word products | 81 | 54 | 45 | 36 |
|---|--:|--:|--:|--:|
| Ice Lake | 115 | 93 | 107 | 101 |
| Granite Rapids | 91 | 75 | 86 | 81 |
| Zen 4 | 118 | 92 | 98 | 101 |

Counted in operations, the nested form brings no gain. Moving from 54 to 36 word products eliminates 18 multiplications of two operations each, yet leaves every 128-bit addition in place. Set against those 36 operations, the formula adds 38 when its sums are shared. Of these, 20 are in the matrix operand, which grows to 36 words. The two totals are 244 and 246 ([count](arguments/scalar-fields/README.md)). The test kernels add 60, as they form the sums of each block separately and require wider carries ([count](arguments/field-counts/out/nested.txt)).

A word product on 64-bit Arm is two multiplications, and the nested form has about as many instructions as the form with 54 (357 instructions, as opposed to 359) but sends a third fewer of them to the multiplier. In [test kernels](../bench/tuning/arm/words521.py) it takes 0.67 to 0.70 of the time on Neoverse N1, a core whose multiplier is slow, and 0.89 to 0.96 on V1 and V2; on N3 it takes the same time ([arm.csv](../bench/results/tuning/arm.csv)). Its drawback is range: sums of more limbs have to fit in a word. The operation count also favours the nested form when many multiplications share one operand, as happens with the [common denominators](03-addition.md#scales-and-isomorphic-curves) in $[k]G$. Once the matrix operand is given, the nested form has 207 operations as opposed to 225, and in the test kernels on independent operands it takes 0.86 to 0.91 of the time on V1, V2 and N3.

A squaring forms each cross product once, with a doubled limb ([Lean](../proofs/NistP/Field/Products.lean)). It has 45 word products and costs approximately three quarters of a multiplication. The gap is small enough that replacing multiplications by squarings can cost more in additions than it saves.

## Carry propagation for P-521

A multiplication leaves nine 128-bit columns. To finish the reduction, each column is split at bit 58 (the last at bit 57) and the excess is propagated. This step lies on the critical path between dependent multiplications, so where no independent work fills the core, its latency matters more than its instruction count.

In serial carry propagation, each carry is added to the next column before that column is split. After the carry out of the last column is added to limb 0, one more carry passes from limb 0 to limb 1. In parallel carry propagation, all columns are split simultaneously into three pieces destined for three limbs ([Lean](../proofs/NistP/Field/Variants.lean)). This costs an additional instruction for every column and leaves looser limbs. Nath and Sarkar ([2018/985](https://eprint.iacr.org/2018/985)) accept this trade as well. Mixing the two is also possible, for example by running carries serially inside each block of three columns. In [test kernels](../bench/ablations/scalar/README.md) on Ice Lake, Granite Rapids and Zen 4, the mixed and the parallel pattern take 0.94 to 1.02 of the time of the serial one in a dependent chain; the differences do not exceed the scatter of repeated searches.

### Magnitudes

Limbs grow between carry propagations, because additions work limb by limb and a subtraction first adds a multiple of $p$. Each value is thus given a magnitude: a bound on its limbs, known at the time the code is written. At magnitude $`\mu`$, the limbs are at most $`\mu(2^{58}+2^{16})`$ and the top limb is at most $`\mu(2^{57}+2^{16})`$. For the columns to fit in 128 bits, it suffices that the products of the operands' magnitudes, summed over all multiplications that share a reduction, come to no more than 256, and serial carry propagation then returns magnitude 1 ([Lean](../proofs/NistP/Field/Bounds.lean), for one or two multiplications). With signed limbs, half of this bound is allowed ([Lean](../proofs/NistP/Field/Variants.lean)).

The Toeplitz form yields the same finished columns, and its partial sums may wrap modulo $`2^{128}`$, so the bound applies to it as well. Each factor must also fit in a word. Using signed differences, this condition holds up to magnitude 8. If the limbs are also signed, the limits are instead 5 for the [matrix operand](#toeplitz-multiplication-for-p-521) and 15 for the other ([Lean](../proofs/NistP/Field/Bounds.lean)). With unsigned differences the magnitude that counts, in the bound of 256 as well, is that of the biased limbs, which is 4 for limbs within their widths.

### Operands scaled by 8

The spare bits also permit a simpler split. Splitting at bit 58 calls for a double-word shift, which Intel cores execute on the multiplier's port. If both operands are stored multiplied by 8, each column $c$ comes out as $64c$ and the split coincides with the word boundary; the high word equals $`\lfloor c/2^{58}\rfloor`$, while the limb sits in the top 58 bits of the low word ([Lean](../proofs/NistP/Field/Variants.lean)).

The split is correct only while $`c<2^{122}`$. For finished columns this holds whenever the product of the operand magnitudes is at most 4 (256 divided by 64). The next section also splits the columns of *small products*, which multiply three-limb pieces of the operands, or sums of two such pieces, in the ring $`ℤ[u]/(u^3-2)`$, and a product of magnitudes of at most 3 suffices for them ([Lean](../proofs/NistP/Field/OpenProduct.lean)). The scaled factors also have to be representable in a single word. In the small products, this requirement limits one operand to magnitude 3 and limits [the other](../bench/ablations/methods/p521_tower.c), whose limbs are doubled in the terms that wrap round, to magnitude 1. In the Toeplitz form, it allows [the matrix operand](../code/small/gen/hybrid521.go) a magnitude only slightly greater than 1.

The operation count of scalar code hardly changes: nine double-word shifts become nine shifts that rescale the result. This holds unless the limbs stay scaled, as they can in the [chain of squarings](../bench/tuning/arm/words521.py) of a square root, which then takes 0.91 to 0.96 of the time on Neoverse V1, V2 and N3 ([arm.csv](../bench/results/tuning/arm.csv)). With operands written by vector code, as in the next section, one shift per vector does the rescaling: [five shifts](../code/small/gen/hybrid521.go) for an element stored in 128-bit vectors and [three](../code/small/gen/mulx521.go) for one stored in 256-bit vectors.

## Vector-assisted multiplication for P-521

A multiplication's work can be split between the scalar unit and the vector unit. The raw columns come from `mulx` and its additions. Integer vector instructions then recombine them, propagate carries, perform the curve formula's additions and subtractions, and write out the next operands scaled by 8. Hamburg's 2014 code for this prime (`_aux/attic/p521/arch_x86_64_r12` in [libdecaf](https://sourceforge.net/projects/ed448goldilocks/)) has the same split, and also the limb arrangement and the tower of rings described below, which writes the ring of P-521's limbs as one small ring over another. That code takes differences where we take sums.

The P-521 multiplication in general registers in Figure 9.1 spends nearly half of its [389 issue slots](../bench/results/tuning/ports.csv) on additions, shifts, masks, loads and stores around the word products. Unsaturated limbs mean this work has no use for a carry flag, and a vector instruction handles two or four limbs in one slot. The same multiplication with its sums in vector registers takes 344 slots.

Placing neighbouring limbs in neighbouring lanes would make every carry move between lanes. The limbs are therefore grouped by index modulo 3, and each group occupies three lanes of one vector:

| vector | lane 0 | lane 1 | lane 2 |
|---|---|---|---|
| $`A_0`$ | $`a_0`$ | $`a_3`$ | $`a_6`$ |
| $`A_1`$ | $`a_1`$ | $`a_4`$ | $`a_7`$ |
| $`A_2`$ | $`a_2`$ | $`a_5`$ | $`a_8`$ |

Each carry then goes from one vector into the corresponding lane of the next. The carry from $`A_2`$ to $`A_0`$ is the only one that crosses lanes. The arrangement gives $`a=A_0+tA_1+t^2A_2`$, where each $`A_i=(a_i,a_{i+3},a_{i+6})`$ is an element of the three-limb ring $`ℤ[u]/(u^3-2)`$ with $`u=t^3`$. Multiplying by $u$ rotates a vector by one lane and doubles the limb that wraps around. The same happens to the crossing carry, except that there is no doubling if limb 8 is split at bit 57. On this tower of two rings the multiplication is three-way Karatsuba ([Lean](../proofs/NistP/Field/Towers.lean)), once more with six small products of nine word products, and every factor is unsigned:

```
P0 = A0·B0    P1 = A1·B1    P2 = A2·B2    Pij = (Ai + Aj)·(Bi + Bj)
C0 = P0 + u·(P12 − P1 − P2)    C1 = P01 − P0 − P1 + u·P2    C2 = P02 − P0 − P2 + P1
```

In purely scalar test kernels it runs 5 to 13% slower than the Toeplitz form. The reason for using it here is that the additions before and after the small products act lane by lane on whole vectors.

The backend [mulx](../code/small/gen/mulx521.go) and its [routine for $[k]P$](../code/small/gen/open521.go) implement this design with 256-bit vectors. A multiplication finishes between the word products of the next one, and in this way the latency of the vector part is hidden. Since the vector instructions perform no multiplication, Cascade Lake and Ice Lake do not reduce their [frequency](11-machine.md#frequency-levels); Granite Rapids, by contrast, [counts all work](11-machine.md#granite-rapids), additions and scalar instructions included, in setting its frequency.

On Ice Lake wide vector units [must warm up](11-machine.md#power-down-and-warm-up-of-wide-units) after a pause. If the calls are separated by 0.7 to 3 ms of scalar work, ECDH on P-521 in mulx costs 1.7 to 2.9 times what it costs back to back, and ECDH on P-384, which has no instruction wider than 128 bits, costs 1.01 times as much ([pauses.csv](../bench/clock/results/ice-lake-8375c/pauses.csv)). The design also works with 128-bit vectors, which need no warm-up. In that form the limbs are paired as $(i,i+3)$ and $(6,7)$, and limb 8 is left unpaired. A [test kernel](../bench/ablations/methods/p521_tower.c) provides both widths, and a multiplication takes 1.00 to 1.15 times as long in the narrower on five cores ([results](../bench/ablations/results), methods.csv).

Hamburg ([2015/625](https://eprint.iacr.org/2015/625)) notes that vectors are still of use next to a scalar multiplier. Longa's FourQNEON ([2016/645](https://eprint.iacr.org/2016/645)) divides the work the other way round, and the vector unit does the multiplying there.

### Squaring in 36 word products

Moving the additions into vectors leaves the word products and their accumulation to scalar code, and squarings account for a large part of them. The tower makes it possible to build a squaring from small products of 9, 9, 6 and 12 word products. Its formula regroups that of Chung and Hasan (in [2006/471](https://eprint.iacr.org/2006/471); [Lean](../proofs/NistP/Field/Variants.lean), also [on limbs](../proofs/NistP/Field/Towers.lean)). Hamburg's code also arrives at 36, through six small squarings.

```
U = A2·(A2 + 2·A1)    V = A0·(A0 + 2·A1)    S = (A0 + A1 + A2)²    D = A0² − u·A2²
C0 = D + u·U          C1 = V − D            C2 = S − U − V
```

The backend mulx and its routine square by means of six small squarings, which reuse the recombination of the multiplication. The form with four small products is a [test kernel](../bench/ablations/methods/p521_tower.c), beside the six squarings and the direct squaring with 45 word products. With 256-bit vectors, that form takes 0.90 to 1.03 of the time of the six squarings on five cores, and the direct squaring 1.04 to 1.21 of the time of the six ([results](../bench/ablations/results), methods.csv). In purely scalar code 36 and 45 word products are [equal within about 5%](../bench/ablations/scalar).

### Passing columns to the vector unit

Scalar code stores each column of a small product as two words. Each high word counts one limb higher, and the high word that wraps round to limb 0 is doubled in that limb. Limb $k$ thereby holds one 64-bit sum of the low parts of column $k$, the high parts of column $k-1$ and one limb of a multiple of $p$ that prevents the sum from going negative. The smallest such multiple for the multiplication is $5p$. The high parts never sum to a negative value, two low parts are subtracted per limb (four at limb 0), and because limb 8 of $p$ has a width of only 57 bits, $4p$ can leave $-2$ in that limb.

For any multiple from $5p$ to $12p$ inclusive and a product of magnitudes of at most 3, each sum fits inside one word (partial sums may wrap, as in [a doubling with uncarried factors](../bench/ablations/methods/p521_open_sums.c), a test kernel). One carry step then leaves a limb of width $w$ below $`2^w+2^6`$ and limb 0 below $`2^{58}+2^7`$ ([Lean](../proofs/NistP/Field/OpenProduct.lean)). The multiple has to come from such a bound and not from tests: with $3p$ approximately one product of random operands in $`2^{25}`$ fails, whereas $`2^{30}`$ products with $4p$ produced no failure ([test](arguments/limb-margins/README.md)). The backend mulx, whose nine limbs all have 58 bits, counts in multiples of $2p$: it adds eight ($16p$) in its multiplication and six ($12p$) to each product in its routine, and its generator [checks the bound](#c-and-rust-implementations).

A 16-byte load across two recent 8-byte stores gets no [store-to-load forwarding](11-machine.md#instruction-scheduling) and stalls until the stores reach the cache. Such a load is either placed well after the stores in the schedule or split into two.

## Mixed radix representations of P-521

Modulo $`2^{521}-1`$, the usual mixed radix, with evenly spaced limbs, is a fixed radix with its limbs permuted. That is true whenever the number of limbs is coprime to 521, and, modulo any $`2^N-1`$, whenever it is coprime to $N$ ([Lean](../proofs/NistP/Field/MixedRadix.lean)). It follows that the narrower multipliers of [chapter 10](10-field-vector.md), which need eleven, twelve or eighteen limbs, again have a Toeplitz matrix that includes the reduction.

The usual mixed radix for $`\ell`$ limbs, as in Curve25519's radix $`2^{25.5}`$, rounds each ideal position up to an integer, which puts limb $i$ at bit $`e_i=\lceil 521i/\ell\rceil`$. The rounding moves it up from the ideal position by a fraction $`f_i/\ell`$ of a bit, where $`f_i=\ell e_i-521i`$. Multiplying two limbs adds their ideal positions exactly modulo 521, and if the two fractions sum to one or more, the product picks up a factor 2. Eleven limbs, 47.36 bits apart, occupy positions 0, 48, 95, 143 and so on; the fraction is 7/11 at bit 48 and 3/11 at bit 95. Squaring the limb at bit 48 gives position 96, which carries twice the weight of the limb at bit 95, as 7/11 + 7/11 = 1 + 3/11 predicts. The numerators add the way exponents of a variable with $`t^{11}=2`$ do.

The field contains such a variable. The element $`2^{1/\ell}`$ is $`t=2^m`$, where $`m\ell\equiv1\pmod{521}`$. It satisfies $`t^\ell=2`$ and $`t^{521}=1`$, so the weight of limb $i$ is $`2^{e_i}=t^{\ell e_i}=t^{f_i}`$. The $`f_i`$ run through $`0,\dots,\ell-1`$, each once. Numbering the limbs by $f$, an order we call ring order, moves the computation into $`ℤ[t]/(t^\ell-2)`$, where the columns of $ab$ are

```math
c_k=\sum_{f+g=k}a_fb_g+2\sum_{f+g=k+\ell}a_fb_g .
```

<img src="../figures/09-ring.png" width="540" alt="Top: a circle of 521 bits with eleven limbs marked at bits 0, 48, 95 and so on, each labelled with a power of t. Lines show multiplication by t, joining t^0 to t^1 to t^2 and so on, and form a star; the line from t^10 back to t^0 is orange, a factor of 2. Small circles show the same for 9 and 18 limbs (plain polygons) and 12 limbs (a star). Bottom: two 11 by 11 matrices of multiplication by a. With limbs ordered by bit position the doubled entries are scattered; with limbs ordered by power of t they form the upper triangle.">

*Figure 9.3. Each limb position labelled with its exponent of $t$ (for eleven limbs, $`t^7`$ at bit 48 and $`t^3`$ at bit 95), and multiplication by $a$ as a matrix in bit order and in ring order; in ring order the doubled entries fill the upper triangle.*

Storing the limbs of $2a$ in memory before those of $a$ means that all columns can execute identical code over a sliding window. The three-way Toeplitz split works unchanged for 12 or 18 limbs, and for 11 limbs once their matrix, which is still that of $`t^{11}=2`$, is viewed as a corner of a Toeplitz matrix of order 12 and the vector operand is extended by a zero ([Lean](../proofs/NistP/Field/Products.lean)); the tower is restricted to numbers of limbs divisible by three. Apart from the carries, nothing follows the order of the bits.

The parameters below are the widths in bits, $`f_i`$ in bit order, and the [kinds of code](01-problem.md#implementations) that use each representation.

| $`\ell`$ | $m$ | widths | $`f_i`$ | runs in |
|---|---|---|---|---|
| 9 | 58 | 58, last 57 | $i$ | main calls (portable; mulx and sve with the last limb at 58 bits; general registers in neon; Go on arm64); routines in general registers; the chain of the routine with AVX2 |
| 11 | 379 | 48 and 47 | $`7i \bmod 11`$ | main calls (ifma, ifma128, Go with IFMA); routines with IFMA |
| 12 | 304 | 44 and 43 | $`7i \bmod 12`$ | test kernels ([one](../bench/ablations/methods/blocks.c) has two halves of six, at other bits) |
| 18 | 29 | 29, last 28 | $i$ | main calls (avx2, neon); the routine with AVX2 |

For general $`\ell`$ and $`i,j<\ell`$, $`f_i\equiv{-521}i\pmod\ell`$ and $`e_i+e_j-521[i+j\ge\ell]-e_{(i+j)\bmod\ell}=[f_i+f_j\ge\ell]`$, with a bracket equal to 1 if its condition is true and to 0 otherwise ([Lean](../proofs/NistP/Field/MixedRadix.lean)). For ten limbs $`f_i={-i}\bmod 10`$, which reverses the order; [chapter 10](10-field-vector.md#p-521-in-ten-52-bit-limbs) uses ten limbs with a different scaling.

The ring has no Chinese-remainder decomposition with integer coefficients, because $`t^\ell-2`$ is irreducible over the integers ([Lean](../proofs/NistP/Field/Tables521.lean)), and hence over the rationals. Weights that are powers of 2 give no negacyclic form either, because $-1$ is not a power of 2 modulo $p$, where 2 has order 521 ([Lean](../proofs/NistP/Field/ScalarMore.lean)). [Chapter 10](10-field-vector.md#alternatives) has a splitting over the reals.

Granger and Scott's multiplication ([2014/852](https://eprint.iacr.org/2014/852)) is built on the relation $`t^9=2`$, and they trace it to Langley's code in OpenSSL. The same positions $`e_i`$ appear in the irrational-base transform of Crandall and Fagin. The ring itself, with 10 and 22 loose coefficients, has been employed elsewhere as a modular number system ([Didier, Dosso and Véron](https://arxiv.org/abs/1901.11485), appendix A; [MPHELL](https://www-fourier.univ-grenoble-alpes.fr/mphell/doc-v5/mphell-amns_8c_source.html)).

<details><summary>Other operations modulo the P-521 prime</summary>

- If every value carries a factor $`1/\kappa`$, which constants and tables absorb, a multiplication is free to return any fixed multiple $`\kappa ab`$ of the product ([Lean](../proofs/NistP/Field/Variants.lean)). On either curve, a table of points can also omit the factor if $`\kappa`$ is a power of two. When the table is read at a [scale](03-addition.md#scales-and-isomorphic-curves) $f$ that is a power of two, shifts and a fold turn its entries into $`f^2x/\kappa`$ and $`f^3y/\kappa`$. The scale is chosen to keep the shifts short, and it is removed together with the denominator at the end. No code does this.
- As long as the limbs stay within their widths, negation complements the bits and halving rotates the 521 bits by one ([Lean](../proofs/NistP/Field/Reduce521.lean)). Limbs that exceed their widths are halved without a carry: each is shifted down by one, and its low bit is added at the top of the limb below, with the low bit of the lowest limb added at the top of the highest ([generator](../code/small/gen/split521.go)).
- Folding the product of two residues below $p$ twice at bit 521 brings it below $p$ without a comparison ([Lean](../proofs/NistP/Field/Reduce521.lean)).
- Any $x<2p$ has residue $x-qp$ below $p$, where $`q=(x+1)\gg521`$ ([Lean](../proofs/NistP/Field/ReduceMore.lean), as are the next two).
- A non-zero $a$ is a square if and only if $`a^{2^{520}}=a`$.
- Division by 3 takes a high multiplication on every limb, and the last remainder is spread over all of them: $`2^{522}-1`$ is a multiple of 3 and congruent to 1 modulo $p$. A carry step has to follow.

</details>

## Multiplication for P-384

P-384 leaves no spare bits, which rules out the techniques above; the aim here is to keep both carry ports busy. A multiplication is made of six rows, each being the six words of one operand multiplied by one word of the other. Every row produces six low halves and six high halves. Each set goes into the running total through a carry chain. If there is only one carry flag, the two chains cannot be interleaved. `adcx` and `adox` propagate their carries through separate flags, so a row can put its low halves on one chain and its high halves on the other. The function `bignum_mul_6_12` in s2n-bignum multiplies six words by six words with this arrangement, and it is one of the forms in our [test kernels](../bench/ablations/scalar/f384.py).

Compilers use only one flag. In compiled code a row can be split by parity. The products with words 0, 2 and 4 of the operand cover words 0–1, 2–3 and 4–5 of the row and do not overlap; neither do the products with the odd words. The row thus becomes two chains in sequence on one flag ([Lean](../proofs/NistP/Field/Rows.lean)), and no temporaries are needed.

A row may also be summed on one chain before it goes into the running total. This adds no instructions (13 additions either way), and each word of the total then waits for one addition from each row, not two. A chain can start with `add`, or with `clc` followed by `adc`. Starting with `add` is shorter, but `add` may be issued to a port that `mulx` needs ([chapter 11](11-machine.md#instruction-scheduling)). The [schedule search](12-search-measure.md#searching-for-instruction-schedules) chooses how each sum starts and which flag it uses in the [test kernels](../bench/ablations/scalar/README.md). The [handlers](01-problem.md#implementations) of mulx and the [routines for x86-64](../code/small/gen/words384x.go) sum each row on one flag and add it to the total on the other.

## Reduction for P-384

The twelve words left by the rows are brought down to six by two folds that use no word products. The carry out of the last fold determines the final correction. The reduction accounts for roughly one third of the carries in a multiplication. Montgomery reduction, the common choice for this prime in 64-bit code, is slower in our measurements on three x86-64 cores and on Neoverse V1, V2 and N3, and at most 3% faster or slower on N1 ([arm.csv](../bench/results/tuning/arm.csv)).

The difference $`\delta=2^{384}-p=2^{128}+2^{96}-2^{32}+1`$ spans slightly more than two words. Each fold substitutes $`\delta h`$ for $`2^{384}h`$, i.e. four shifted copies of the high words $h$. Two of the copies are word-aligned. The remaining two, at offsets of 32 and 96 bits, are one word apart, so both are taken from a single copy of $h$ shifted by half a word. With $`y=2^{64}`$,

```math
h\delta=h+y^2h+(y-1)e,\qquad e=2^{32}h .
```

A first fold brings the top three words down, leaving nine words and a carry. A second brings three more down, together with that carry, and leaves six words and a carry. A sum of products extends a few bits past word 11, and these bits are folded in along with $`h`$.

<img src="../figures/09-fold.png" width="540" alt="P-384 reduction in two folds of three words, with columns as twelve 64-bit words. The top three words, h, are added back at word 3 in four copies: unshifted, shifted by 128 bits, by 96 bits, and subtracted at 32 bits; the last two straddle word borders and come from one shift by 32 bits. A constant 2^384 is added too. Nine words remain; their top three, h′, are folded the same way at word 0. Six words and a carry remain: if the carry is set the value is at least p; if it is clear p is added back by a masked addition.">

*Figure 9.4. Both folds and the final correction, to scale.*

The final carry can double as the comparison with $p$. Since the folded value $v$ is below $2p$, at most one subtraction of $p$ is left, and $`v\ge p`$ is equivalent to $`v+\delta\ge2^{384}`$. Should the folds return $`v+\delta`$ rather than $v$, a carry out of the six words indicates $`v\ge p`$, and the six words then hold $v-p$. Without a carry, a masked addition adds $p$ back. The extra $`\delta`$ adds no work: the first fold carries $`2^{384}`$ as one extra unit in a word it must add anyway, and the second fold turns that unit into $`\delta`$. The result is below $p$ ([Lean](../proofs/NistP/Field/Reduce384Words.lean), stated on words). The [reduction shared by the routines for x86-64](../code/small/gen/words384x.go) has [68 instructions](../bench/results/tuning/kernels.csv), of which 38 add or subtract with an incoming carry. The reduction in the [backend mulx](../code/small/gen/mulx384.go) takes 78 of the 208 instructions of a multiplication, and 37 of the 78 have an incoming carry ([counts](arguments/compiled-carries/out/small.csv)).

The procedure amounts to Solinas' reduction regrouped for 64-bit words. [Nettle](https://www.lysator.liu.se/~nisse/nettle/) groups it likewise, in folds of four and two words ([Lean](../proofs/NistP/Field/ReduceMore.lean), for such folds), and the extra $`\delta`$ corresponds to the quotient $`h+1`$ in s2n-bignum's `bignum_cmul_p384`.

For this prime Montgomery reduction is also free of multiplications, because $`-1/p\equiv2^{32}+1\pmod{y}`$ ([Lean](../proofs/NistP/Field/Montgomery.lean)). Each quotient step, however, depends on its predecessor, and the total work is greater. In the [test kernels](../bench/ablations/scalar), a multiplication with its six stores needs 170 operations with two folds and 186 with Montgomery reduction in steps of two words ([count](arguments/alternatives-fields/out/scalar.txt)). On Ice Lake, Granite Rapids and Zen 4, Montgomery reduction in such steps slows a multiplication by a factor between 1.10 and 1.16, and a doubling by a factor between 1.13 and 1.19, relative to two folds ([ratios](../bench/results/ratios-more.txt)).

During a reduction, which is a serial chain, the multiplier sits idle. The reduction's latency can be hidden by cutting it into three stages and interleaving these with the rows of the next independent multiplication. In assembly, most of this overlap is found by a [schedule search](12-search-measure.md#searching-for-instruction-schedules), or the generator [weaves the two](../code/small/gen/full384.go) according to a rule, as it does for the routines on AArch64. For a compiler, the source must state the order explicitly, as in [a test kernel](../bench/ablations/methods/p384_order.c). This kernel's time on eight cores is 0.79 to 1.04 times that of the same code with the stages placed after the rows. Relative to the C implementation, which finishes each multiplication with its folds, the kernel takes 0.84 to 0.96 of the time on Neoverse N1, V1 and V2. On x86-64 the ratio is 0.85 to 1.18, with no steady gain ([results](../bench/ablations/results), methods.csv).

### The folds at word level

The input is $`w_0,\dots,w_{11}`$, together with a word $`h_3<2^{32}-1`$ above them that holds the extra bits of a sum of products. We set $`h=(h_0,\dots,h_3)=(w_9,w_{10},w_{11},h_3)`$ and $`t_i=w_i`$; the words $`e_0,\dots,e_3`$ of $e$ come from double-word shifts. The first fold is made of four chains:

```
A   t3..t7 += h0, h1, h2, h1, h2               g = carry + h3       (h, and the top of y²h)
B   t3 −= e0;  f0..f3 = e0−e1, e1−e2, e2−e3, e3   with borrows       ((y − 1)e)
C   f1 += h0;  f2 += h3 + 1;  carry into f3                          (the 1 is 2^384)
D   t4..t8 += f0, f1, f2, f3, g                carry g3
```

The copy $h$ is added at words 3 to 6 and $`y^2h`$ at words 5 to 8. Chain A takes the words that do not collide, and chain C the two that do, $`h_0`$ at word 5 and $`h_3`$ at word 6. The second fold repeats this for $`h=(t_6,t_7,t_8,g_3)`$, into words 0 to 5, without the 1. Masked by $k$, a word of all zeros or all ones, the words of $p$ are $`k\wedge(2^{32}-1)`$, $`k\ll32`$, $2k$, $k$, $k$, $k$. A single value $x\le p$ can be subtracted from the low six words before the folds, the borrow coming from the 1 in chain C; [further ones](../code/small/gen/full384.go) are added as $p-x$.

<details><summary>Variants of the reduction, squaring, and reduction modulo the group order</summary>

An estimate of the quotient cannot stand in for the final correction, because the remainder fits in six words only if the estimate undershoots the exact quotient by at most $`\delta/p\approx2^{-256}`$ ([argument](arguments/scalar-fields/README.md#p-384-the-final-correction-and-unreduced-sums)). Taking $`x=2^{32}`$, the multiple $`p(x^2+x+1)`$ is $-1$ modulo $`2^{129}`$ ([Lean](../proofs/NistP/Field/ReduceMore.lean)) and removes the quotient step of Montgomery reduction. It has 449 bits, though, so a fold from above is needed again.

After Kaihara and Takagi (see [2017/1057](https://eprint.iacr.org/2017/1057)), two words can be reduced from below and four from above, with one shared shift and stray constants that sum to $`(x-1)(y-1)+y+y^2=\delta`$, again with $`x=2^{32}`$. In the test kernels, a doubling that uses this reduction and one that uses two folds differ by no more than about 5%. A test kernel on [fourteen limbs in NEON](10-field-vector.md#products-in-neon) also reduces from both ends.

A squaring has 15 cross products. Grouped into layers of non-overlapping products ($(2,3)$; $(1,3)(2,4)$; $(1,2)(1,4)(3,4)$; $(0,2)(0,4)(1,5)(3,5)$; $(0,1)(0,3)(0,5)(2,5)(4,5)$), they take 24 additions to sum, where summing by rows takes 28 ([count](arguments/scalar-fields/p384.py)). The [routines on six words for AArch64](../code/small/gen/full384.go) use the layers.

Each of the two group orders $`n`$ is a power of two minus a number of half the size (190 and 259 bits). A fold then amounts to a short multiplication, and two folds bring $ab+c$ below $2n$ for $`a,b,c<n`$, a bound proved in [Lean](../proofs/NistP/Field/ReduceN.lean). The [example Schnorr scheme](../examples/schnorr/order.h) reduces its scalars and hash values in this way. A [test kernel](../bench/ablations/methods/order_folds.c) compares the folds with Montgomery multiplication, the method of the main calls, with both written in the same way. On eight cores the folds take 0.82 to 0.93 of the time of Montgomery multiplication under clang and 0.92 to 1.32 of that time under gcc ([results](../bench/ablations/results), methods.csv).

</details>

## Lazy reduction

Curve formulas contain many sums of products, and the products in a sum can share one reduction. Pairing implementations have long done this (Aranha et al., [2010/526](https://eprint.iacr.org/2010/526); Longa, [2022/367](https://eprint.iacr.org/2022/367)). For P-384, adding the rows of a second multiplication on top of the first double-width result lowers the cost of $ab+cd$ to 338 instructions; two separate multiplications need 384 ([routines for x86-64](../code/small/gen/words384x.go), [counts](../bench/results/tuning/kernels.csv)). On P-521 the products of a sum can share the carry propagation, as they do in the routines in general registers, and they can share the recombination that precedes it. In the [routines with IFMA](10-field-vector.md#routines), sharing both cuts $ab+cd$ from 556 vector operations to 481 (same file), a similar relative saving.

Subtracting double-width values, as in $ab-cd$, needs a bias or a borrow. It is better to arrange the formula to use only additions. The state of the [doubling in tangent coordinates](02-doubling.md#tangent-coordinates) is $(X,N,Z,L)$, with $N=2Y$ and $L$ the numerator of the tangent slope. If this doubling, as chapter 2 gives it, is changed to return $-2P$ and to keep $G={-N^2}$ rather than $g=N^2$, then [all terms in its sums are positive](../formulas/catalogue/doubling/dbl-tangent-negsq-4m4s.formula):

```
G = −N²    v = X·G    X' = L² + 2v    D = X' + v
N' = 2·L·D + G²    L' = D² + L·N'    Z' = N·Z
```

The eight multiplications share six reductions. In the P-384 [test kernels](../bench/ablations/scalar), a doubling with a reduction after each multiplication is slower by a factor between 1.13 and 1.18 on Ice Lake, Granite Rapids and Zen 4 ([ratios](../bench/results/ratios-more.txt)). The sign of the result is public, because the number of steps is. The negation still needed, in $G$, takes no chain of its own: the last step of a reduction can subtract the six words from the masked $p$ rather than add it ([Lean](../proofs/NistP/Field/Reduce384Words.lean)). Terms like $2v$ are added to the double-width product before its reduction.

A form of the doubling with [seven multiplications](02-doubling.md#seven-multiplications) also needs six reductions, but it has more additions and subtractions, and their cost decides which of the two forms to use ([measurements](02-doubling.md#comparison-and-measurements)). For P-384 in six words, in which each addition is a carry chain, the routines for $[k]P$ use eight multiplications, in the form above on x86-64 and, on AArch64, in a form that negates $v$ in place of $G$ and defers the last product of $L'$ to the next step. P-521 has cheap additions, and its routines for $[k]P$ in general registers use seven multiplications.

### Operand classes

Lazy reduction moves the risk of error from the field operations to the code that connects them. P-384 code distinguishes two classes of values: canonical ones (below $p$) and arbitrary six-word values. Multiplications accept arbitrary values and return canonical ones; a subtraction, by contrast, needs its subtrahend to be canonical, and an addition needs one of its addends to be canonical ([Lean](../proofs/NistP/Field/Reduce384Words.lean)). Passing an unreduced sum where a canonical value is required seldom fails. For instance, the addition $a+a$ gives a wrong result on the top $`2^{127}+2^{95}-2^{31}`$ of the $`2^{384}`$ values ([Lean](../proofs/NistP/Field/ScalarMore.lean)). Random tests miss these, yet a [chosen point](arguments/scalar-fields/README.md#p-384-the-final-correction-and-unreduced-sums) can put a sum like $x+y$ in that range.

We treat the class as a type, much like the tight and loose bounds of Fiat Cryptography. For the routines in general registers, the generator follows the class of each value, or the ranges of its limbs, from line to line of a formula and halts on any contract violation ([x86-64](../code/small/gen/words384x.go), [AArch64](../code/small/gen/full384.go)). A reduction that also negates its result returns $p$ for zero, so canonical means at most $p$ in the routines for P-384. They have a third class, for the ordinates of table entries, which holds values raised by $`(\delta-1)/2`$; the negative of such a value is the complement of its words. Outside the routines, the C, Rust and Go implementations keep six-word values below $p$ at all times. For the backends whose sums do not carry, a test in [C](../code/small/tests/program_test.c) and a test in [Go](../go/comb_test.go) follow the number of uncarried terms in every element through the operations, except inside the loops that a backend runs as one handler; the test in C works on the bytecode programs, which Rust shares.

## Comparison with s2n-bignum

AWS-LC uses s2n-bignum, a library written in assembly and proved in HOL Light. Its routines are of very high quality. In timings on Ice Lake and Cascade Lake outside any curve formula, the multiplications of the shared assembly for both curves, and its squaring for P-384, are faster than those of s2n-bignum. For P-521, our squaring is not faster with one chain or with two. The outputs differ. Those of s2n-bignum are fully reduced words, while ours are at most $p$ on P-384 and loose limbs on P-521.

The table gives core cycles per operation, [timed in a single process](../figures/src/experiments/waterfall/) through an entry from C. The figure to the left of each slash is for one dependent chain, and the figure to the right is for two independent chains. Our rows time the products of the [routines](../code/small/gen/words384x.go) on P-384 and the [handlers of mulx](../code/small/gen/mulx521.go) on P-521, where the two chains share one call. Each figure is the median, over [three runs](../figures/src/experiments/waterfall/results/), of a lower quartile.

| | P-384 multiplication | squaring | P-521 multiplication | squaring |
|---|---|---|---|---|
| shared assembly, Ice Lake | 93 / 74 | 76 / 59 | 117 / 98 | 95 / 81 |
| s2n-bignum, Ice Lake | 129 / 105 | 113 / 92 | 141 / 126 | 90 / 79 |
| shared assembly, Cascade Lake | 86 / 75 | 75 / 64 | 126 / 107 | 104 / 86 |
| s2n-bignum, Cascade Lake | 126 / 112 | 102 / 93 | 128 / 118 | 87 / 83 |

On P-384, s2n-bignum performs Montgomery reduction, but the gap between 93 and 129 cycles combines the effect of that method with the effect of the code.

On Ice Lake, our multiplication for P-521 takes about 0.8 of the time of s2n-bignum's. Our squaring has an advantage only when more independent work is available. With eight independent operands, which our squaring handles in one call, it needs 66 cycles on Ice Lake, and the squaring of s2n-bignum needs 82. In complete calls (entire operations, from input bytes to output bytes), unsaturated limbs also save work around the multiplications through additions without carries and shared operands. We have not timed these savings separately ([appendix E](E-results.md#by-step)).

The calling context also matters. On Ice Lake the vector-assisted P-521 multiplication takes 117 cycles when it begins and ends within one call from C, whose entry saves and restores six registers. It takes 94 cycles when a call has eight independent multiplications, each ending inside the next ([results](../figures/src/experiments/waterfall/results/)). When the handler's loop and the entry are removed, a run of these multiplications takes 84 cycles each ([routines.csv](../bench/ablations/results/ice-lake/routines.csv), Figure 9.1). The purely scalar test kernel, inlined in its loop, takes 93 cycles in a dependent chain.

## Compiled C and Rust

For ECDH on Ice Lake, the portable C, built for baseline x86-64, needs about 1.5 times as many cycles as the backend mulx, which runs the same programs, and about 1.8 times as many as mulx with its routines. This holds on both curves ([portable.csv](../bench/results/tuning/portable.csv)). Compilers lose ground in carry handling, register allocation and instruction scheduling.

Source code can take three measures to limit the loss. Intrinsics give access to the add-with-carry instructions. Scheduling hints are `asm` statements, most of them empty, that pin a value to a register or fix an order. The main steps can be written interleaved, with results stored in place: the folds of P-384 between the rows of the following multiplication, and the additions of P-521, two limbs at a time in vectors, between the multiplications. P-384 relies on the intrinsics: without them, ECDH needs 2.4 times the cycles under gcc 13 and 1.4 times under clang 18. Test kernels have hints and interleaved source for [P-384](../bench/ablations/methods/p384_order.c) and hints for [P-521](../bench/ablations/methods/p521_columns.c), where a single multiplication takes 8 to 20% longer with them under gcc and is seldom faster under clang ([results](../bench/ablations/results), methods.csv). The [barriers on masks](13-constant-time.md#compilers-and-value-barriers) are statements of the same kind as the hints. They must remain in every build, since without them a compiler can turn masks into branches.

The portable C of the C implementation is written to be read, and of the three measures takes only the intrinsics, which gcc 13 lacks on AArch64. The table counts one P-384 multiplication with its reduction, compiled at `-O2` from [p384.c](../code/small/c/p384.c) ([counts](arguments/compiled-carries/out/small.csv)). Neither compiler emits `adox`, even with ADX turned on. Carries count as copied only by instructions such as `set`, `cset` and `cinc`; the assembly's reduction copies three with `adc` instead. The last column counts the instructions that access the stack or scratch memory. For compiled code it includes the registers saved and restored at each multiplication, which the assembly does once for a whole bytecode program.

| | instructions | with a carry in | carries copied to registers | accesses to the stack or scratch memory |
|---|--:|--:|--:|--:|
| mulx backend, assembly | 208 | 108 | 0 | 8 |
| clang 18, x86-64 with BMI2 and ADX | 268 | 90 | 8 | 75 |
| gcc 13, x86-64 with BMI2 and ADX | 326 | 89 | 19 | 68 |
| clang 18, baseline x86-64 | 390 | 90 | 8 | 118 |
| gcc 13, baseline x86-64 | 377 | 89 | 19 | 58 |
| clang 18, AArch64 | 313 | 83 | 15 | 86 |
| gcc 13, AArch64 | 541 | 7 | 168 | 40 |

The compiled code uses the intrinsics in every row except the last. From plain 128-bit sums, clang 18 with BMI2 and ADX produces 482 instructions, copies 51 carries to registers and makes 106 accesses to the stack.

<details><summary>Other compilers</summary>

On Cascade Lake, Ice Lake and Granite Rapids, ECDH in the clang 18 build differs by no more than 5% from ECDH in the portable C built by gcc 13 for baseline x86-64. The portable Rust, whose P-384 rows are plain 128-bit sums, takes 1.02 to 1.24 times as long ([small.csv](../bench/results/small.csv)).

For 64-bit Arm, gcc 13 generates almost no carry chains from plain C, as the last row of the table shows. If each chain of three to six links is put in [one `asm` statement](arguments/compiled-carries/chains.c), the same multiplication takes 236 instructions, 88 of them with a carry in, and copies 9 carries. Under gcc, a [test kernel](../bench/ablations/methods/p384_chains.c) with such statements takes about half as long as the plain C on Neoverse V1 and V2, and 0.85 times as long on N1. Under clang it takes the same time as the plain C ([results](../bench/ablations/results), methods.csv). Written as a comparison of words, a carry may also be [compiled into a branch](13-constant-time.md#compilers-and-value-barriers). The C implementation places no chains in `asm`, and under gcc 13 on Arm its P-384 carries are plain 128-bit sums. In that build, ECDH with the portable backend on Neoverse V2 takes 267 microseconds for P-384, longer than the 204 microseconds for P-521 ([small.csv](../bench/results/small.csv)).

</details>

## 64-bit Arm

Most of these choices carry over to the general registers of 64-bit Arm. Each word product is a pair of instructions, `mul` and `umulh`. Neoverse V1 and V2 finish a word product each cycle, and N1 finishes one every seven cycles ([chapter 11](11-machine.md#other-cores)). A multiplier as slow as the one in N1 makes saving word products profitable even for P-384.

On Neoverse V1, ECDH in the portable C, from the better of gcc 13 and clang 18, takes 1.84 times as long as in the backend words on P-384 and as in neon on P-521 ([small.csv](../bench/results/small.csv)). Both backends multiply in general registers and in NEON at the same time.

### Six words for P-384

Each figure below gives the cycles per P-384 doubling on six words in [test kernels](../bench/tuning/arm/scalar384.py) ([arm.csv](../bench/results/tuning/arm.csv)) and is the best of three rule-based schedules. One level of Karatsuba leaves 27 of the 36 word products. Computing each three-by-three-word multiplication with six products where nine would be needed leaves 18.

| word products per field multiplication | N1 | V1 | V2 | N3 |
|---|--:|--:|--:|--:|
| 36, two folds | 1,598 | 486 | 467 | 607 |
| 27 (Karatsuba) | 1,355 | 496 | 468 | 586 |
| 18 | 1,103 | 558 | 516 | 608 |
| 36, Montgomery reduction word by word | 1,601 | 567 | 520 | 663 |

N1 runs faster with fewer word products, and by the same reasoning the doubling in [seven field multiplications](02-doubling.md#cost-in-scalar-code) is the better choice on that core. The C and Rust implementations go further on N1 and multiply [short limbs](10-field-vector.md#arm-backends-of-the-c-and-rust-implementations) in general registers too, at one product per cycle.

On the cores with a fast multiplier the extra carries take about as many cycles as the saved word products would have taken. One level of Karatsuba costs 2% on V1, makes no difference on V2 and saves 3.5% on N3, and the form with 18 word products is slower on V1 and V2. The comparison is tilted towards these two forms, because in each case their code is the fastest of several arrangements timed on these cores, while the code with 36 word products was not chosen in this way. On six words, the backend words and the routines retain the simplest form, with 36 word products and two folds.

Multiplications and carries overlap only partially: on V1, V2 and N3, a row of 12 multiply instructions and 13 additions on carry chains runs in 9.3 to 9.4 cycles, or 2.7 instructions per cycle ([arm.csv](../bench/results/tuning/arm.csv)). In the [routine for $[k]P$](../code/small/gen/times384.go) a whole formula, such as the eight-multiplication doubling, is one piece of code, so that a reduction is interleaved with the rows of an independent multiplication.

### Assistance from NEON

The two routines for P-521 on AArch64 split the work. The general registers compute the 54 word products of the Toeplitz form, with signed differences, on operands scaled by 8, while NEON combines the blocks of an earlier multiplication, propagates the carries and writes the operands ([generator](../code/small/gen/hybrid521.go)). The overlap requires an order in which no multiplication uses the one before. The [doubling on the state $U,V,F$](02-doubling.md#other-seven-multiplication-forms) has one: $UV$, $Xg$, $L^2$, $g^2$, $LD$, $ZN$, $N'^2$ ([routine](../code/small/gen/a64times.go)).

On Arm, P-384 can adopt the same division if it is represented in eight signed limbs of 48 bits, with the folds and carries done by NEON. After one level of Karatsuba a multiplication has 48 word products, each column is summed in two words, which hold its final value ([Lean](../proofs/NistP/Field/ScalarMore.lean), for limb products up to $`2^{107}`$), and a doubling consists of seven multiplications. Operands are stored times $`2^8`$, which [puts the split](#operands-scaled-by-8) at bit 48 on the word boundary. A [test kernel](../bench/tuning/arm/limbs48.py) has this form. The table gives the time of the doubling in six words, which has eight multiplications of 36 word products, divided by the time of a doubling on 48-bit limbs ([arm.csv](../bench/results/tuning/arm.csv)). The second row shows how much of the gain remains when the eighth multiplication is not saved.

| doubling on 48-bit limbs | V1 | V2 | N3 |
|---|--:|--:|--:|
| seven multiplications | 1.15 | 1.16 | 1.37 |
| eight multiplications | 1.06 | 1.04 | 1.29 |

On N1 the doubling in seven multiplications on 48-bit limbs takes 1.9 times as long as the doubling in six words with 18 word products.

For P-384, the shared assembly instead divides the work by whole multiplications. The backend words, outside its loop of doublings, and the [routine for $[k]G$](../code/small/gen/a64comb384.go) keep six words in general registers and send [pairs of multiplications](../code/small/gen/four384.go) to NEON.

### Columns summed twice

The backends of the C, Rust and Go implementations run some field multiplications entirely in the general registers, while the vector unit computes others ([chapter 10](10-field-vector.md#neon-and-sve2)). In sve, in Go and in parts of neon and words the limbs of these multiplications are signed words (nine of 58 bits or eight of 48), so that the Toeplitz form and Karatsuba can take differences without a bias. Most of them leave the carry flag unused and, as in the SVE2 lanes, [sum each column twice](../code/small/gen/twosums.go): exactly modulo $`2^{64}`$ with `madd`, and approximately from the top, with one factor shifted up, by `smulh` plus an addition. The carry is obtained from the approximate sum, and the remainder is the exact sum minus the carry's contribution ([chapter 10](10-field-vector.md#columns-summed-twice-in-sve2)). A word product then needs three instructions rather than four, and a scheduler is free to interleave them with the vector instructions. The forms and the exceptions are listed below, for [the C and Rust implementations](#c-and-rust-implementations) and for [the Go implementation](#go-implementation).

## Alternatives

| alternative | drawback | might win if |
|---|---|---|
| P-521 in nine saturated words | 81 word products, and carries in every addition; a multiplication costs 1.2 to 1.4 times the time of one with 54 word products ([kernels](../bench/ablations/scalar)) | each result is wanted in full words, or the core is four-wide; [s2n-bignum's P-521 routines](#comparison-with-s2n-bignum) work this way |
| P-521: Toom-3 on nine limbs | 45 word products, but 254 operations against 244 even with free divisions ([count](arguments/scalar-fields/README.md)) | the matrix operand is reused (213 operations against 225, in transposed form; the nested form takes 207) |
| P-384: Karatsuba on 3 + 3 words | saves nine word products and puts more load on the carry ports | the bottleneck is the multiplier ([Neoverse N1](#64-bit-arm)) |
| P-384: seven limbs of 55 or 56 bits | 49 word products, with a fold that is not aligned | the language offers no carry flag |
| P-384: keeping both $a$ and $`2^{192}a`$, to skip one fold | the copy takes 28 operations to make and saves 19 of 164 at each use ([count](arguments/alternatives-fields/README.md)) | an operand enters several multiplications that are not summed with a square |
| P-384: carries in vectors | saturated words leave nothing to recombine | an unsaturated radix is cheap (8 × 48 bits [on Neoverse V1, V2 and N3](#assistance-from-neon)) |
| inlining all multiplications of a doubling, or a fused routine for every sum | the code grows and can overflow the [micro-op cache](11-machine.md#instruction-decoding) | for inlining, the core decodes the code again regardless ([uses in the code](#routines)); for fusing, the routines are few or small |

## Implementation

For P-521 our implementations rely largely on the Toeplitz form or the tower. For P-384 held in six words, they mostly use rows with two folds.

### C and Rust implementations

The C and Rust implementations multiply in general registers in three backends and in parts of their two other backends for AArch64. Which backend each processor uses is given in [Appendix A](A-lifting.md#choice-of-backend-in-c-and-rust).

| backend | P-521 | P-384 |
|---|---|---|
| portable C | [Toeplitz 54 with unsigned factors, direct squaring, serial carry propagation](../code/small/c/p521.c) | [odd and even rows with carry intrinsics, two folds](../code/small/c/p384.c) |
| mulx (x86-64 assembly on the scalar multiplier `mulx`) | [the tower on operands scaled by 8, with 256-bit vectors; squaring in 36 word products as six small squarings](../code/small/gen/mulx521.go) | [each row summed on one flag and added on the other, two folds](../code/small/gen/mulx384.go) |
| words (AArch64 assembly) | | [rows as two chains on one flag, low halves and then high halves; two folds](../code/small/gen/words384.go), [two of four independent multiplications in NEON](../code/small/gen/four384.go); in the doubling 8 × 48 bits, as in sve but with [direct squaring](../code/small/gen/pairs384.go) (36) |
| general registers in sve | [Toeplitz 54 with signed differences, direct squaring](../code/small/gen/sve521.go) | [8 × 48 bits, two levels of Karatsuba (36 word products), one level in a squaring (30)](../code/small/gen/sve384.go) |
| general registers in neon, cores with a fast multiplier | as in sve for [three of the eight multiplications of a doubling](../code/small/gen/twice521.go) and for [one multiplication of three](../code/small/gen/limbs521.go); in the column step, squarings as in the next row; elsewhere [schoolbook 81 and direct squaring](../code/small/gen/neon521.go) | |
| general registers in neon, other cores | [limbs of 29 bits, one level of Karatsuba, direct squaring](../code/small/gen/limbs521.go) | [pieces of 24 bits, one level of Karatsuba, direct squaring](../code/small/gen/limbs384.go) |

The portable backend in C is written to be read: it is not generated and carries no scheduling hints. The portable [Rust](../code/small/rust/src/) follows the same file layout; its P-384 rows are plain 128-bit sums. On every processor the C and Rust implementations use Montgomery reduction [modulo the group order *n*](../code/small/c/modulus.c).

In the mulx backend for P-521, all nine limbs are split at bit 58. As a result, elements are represented modulo $2p$ and the crossing carry is doubled. The recombined columns and the differences are kept non-negative by a bias of $16p$. Each of the six small products is loaded into vectors four small products after it is stored. This lets the recombination and carry propagation of one multiplication complete within the next. The generator [verifies its tables and constants](../code/small/gen/README.md#ranges-of-limbs). It aborts when the terms do not add up to the product or when a factor, column or sum could overflow.

Because of [the prefetcher of Granite and Emerald Rapids](13-constant-time.md#data-dependent-prefetchers), handlers in the mulx backend for P-384 that multiply, add or subtract several elements take them alternately from the two ends of the array, so that the loads have no constant stride. In mulx, each of the two loops (the doublings in the [slope plane](02-doubling.md#the-slope-plane), and the [column steps](04-variable-base.md#one-sign-per-base) $2R+T$ that add a column of the comb) calls the multiplication and the squaring directly and places the sums between the calls. The column step of words also calls both directly, with the sums between the calls, whether a call makes one product or four at a time (two of them in NEON). On six words, no two multiplications of these backends share a reduction. In neon, the schoolbook multiplication and direct squaring for P-521 sum their 128-bit columns on the carry flag, and NEON propagates the carries.

### Go implementation

The portable backends ([P-521](../go/p521.go), [P-384](../go/p384.go)) are those of the C implementation, expressed through `math/bits`. The 3 × 3 blocks of the Toeplitz form are separate calls, letting the compiler keep nine word products in registers at a time. The portable P-384 squares by calling its multiplication. Arithmetic [modulo *n*](../go/modulus.go) uses Montgomery multiplication.

None of the amd64 backends is built on `mulx`. The arm64 build runs [one or two of the three or four multiplications of a round](../go/_asm/arm64/products.go) in the general registers and sums the columns twice; these are Toeplitz 54 or direct squaring for P-521, and for P-384 Karatsuba on 8 × 48 bits, one level deep beside SVE2 and two deep beside NEON. P-384 switches to [six words](../go/_asm/arm64/words.go) on some arm64 cores. It then uses the rows and folds of the backend words, and its column step computes $ab+c$ with one reduction. The [README of the Go implementation](../go/README.md) lists the backend that each processor gets.

### Routines

Seven [routines](../code/small/MACHINE.md#routines) are built on the scalar multiplier. The [routine in SVE2](10-field-vector.md#routines) uses it as the sve backend does. The generator writes the seven from formulas on named values, line by line. On six words they have the shared reductions, operand classes and interleaved reductions that the handlers lack.

| | x86-64 | AArch64 |
|---|---|---|
| P-521 | $[k]P$: [the tower and squarings of mulx, with products that stay uncarried and the parts of different lines interleaved](../code/small/gen/open521.go) | $[k]G$, $[k]P$: [Toeplitz 54 and direct squaring with NEON](../code/small/gen/hybrid521.go), [sums of uncarried products](../code/small/gen/a64turns.go) |
| P-384 | $[k]G$, $[k]P$: [rows summed on one flag and added on the other, two folds, sums of products with one reduction](../code/small/gen/words384x.go) | $[k]G$, $[k]P$: [six words, squarings in layers, two folds, sums with one reduction, woven into the next products](../code/small/gen/full384.go); for $[k]G$ also [pairs in NEON](../code/small/gen/a64comb384.go) |

On x86-64 both routines for $[k]P$ inline the multiplications of a doubling, so the doubling has 1,386 instructions on P-384 and 1,785 instructions on P-521 ([counts](../bench/results/tuning/kernels.csv)). The addition calls its multiplications on P-384 and inlines them on P-521, and the tables are built by calls. On AArch64 the doublings and additions of $[k]P$ are also inlined, and the tables call their products. On P-521 the called piece of code, which $[k]G$ also calls, does one multiplication and finishes an earlier one. All cores that run a routine share [one order of its instructions](12-search-measure.md#schedules-on-other-cores).

### Proofs

[proofs/NistP/Field](../proofs/NistP/Field/) holds the theorems on the methods. Provided the comb tables of points (those of $G$, and in ECDH those of the peer's point) are correct, the operations on secrets built on the backends of the C and Rust implementations (key generation, ECDH, signing) return the specified result, or else report failure if a secret is out of range or produces no signature ([Lean](../proofs/NistP/Small/README.md#state)). This statement is proved in three places.

- For the assembly (mulx on [P-521](../proofs/NistP/Small/X86/SecretMulx521.lean) and [P-384](../proofs/NistP/Small/X86/SecretMulx384.lean), [words](../proofs/NistP/Small/A64/Main384w.lean), the vector backends in [chapter 10](10-field-vector.md#proofs)) and the portable C ([P-521](../proofs/NistP/Small/Text/Runs521.lean), [P-384](../proofs/NistP/Small/Text/Runs384.lean)), it is proved, in our models of the processors and of C, for the [bytecode program](A-lifting.md#the-c-and-rust-implementations) (a list of interpreter instructions with no data-dependent branch) that handles the secret.
- For the C functions around the assembly it is proved in [listed cases](F-glossary.md#marks-and-evidence), given that calls of the assembly are runs of the processor model, and in all cases for one build that uses a stand-in (a function with the properties proved for the call) for each call of the assembly.
- For the Rust it is proved under listed premises, on entire functions in [their translation by Charon and Aeneas](../proofs/NistP/Small/Aeneas/README.md#what-is-trusted).

Each routine of this chapter has a theorem in the same models. It assumes $1\le k<n$, for $[k]P$ a finite point in canonical Jacobian coordinates, a result stored apart from the inputs, and the [listed premises](../proofs/NistP/Routines/README.md). From these it concludes that the routine returns Jacobian coordinates of the multiple, observes the calling convention when it returns and accesses only its buffers, tables and stack, and that its branches and addresses do not depend on the contents of its buffers (x86-64: [Base](../proofs/NistP/Routines/Adx384/Base.lean) for $[k]G$ and [Times](../proofs/NistP/Routines/Adx384/Times.lean) for $[k]P$ on P-384, and [$[k]P$ on P-521](../proofs/NistP/Routines/Adx521/MulTop.lean); AArch64: [Base384](../proofs/NistP/Routines/A64/Base384/Top.lean), [Times384](../proofs/NistP/Routines/A64/Times384/Main.lean), [Base521](../proofs/NistP/Routines/A64/Base521/Main.lean), [Times521](../proofs/NistP/Routines/A64/Times521/Top.lean)). The interpreter, not the routine, does the [clearing](13-constant-time.md#clearing-secrets), and the calls of the assembly that run through routines have [the same statement](../SOUNDNESS.md#assembly-shared-by-c-and-rust) as those that do not. Test kernels are tested, not proved.

The claims for [the C and Rust implementations](../SOUNDNESS.md#c-and-rust-implementations) and [the Go implementation](../SOUNDNESS.md#go-implementation), together with their assumptions, are stated in SOUNDNESS.md.
