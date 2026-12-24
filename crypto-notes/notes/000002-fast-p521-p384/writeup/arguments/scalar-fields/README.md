# Counts and small facts for field arithmetic in scalar code

Here are operation counts for P-384 and P-521 field arithmetic in scalar code, which [chapter 9](../../09-field-scalar.md) of [this note](../../../README.md) covers, and two short arguments on P-384, the second partly in Lean. Of the forms counted for P-521, the fewest operations are needed by the [Toeplitz form](../../09-field-scalar.md#three-way-splitting), which computes the product as a Toeplitz matrix-vector product using 54 word products. When the matrix operand is known, the lowest count belongs instead to the nested Toeplitz form, which repeats the same splitting once more and has 36 word products. The matrix operand consists of the words computed from one factor, and subsequent multiplications by that factor can reuse them. On P-384, a quotient estimate can stand in for the [final correction](../../09-field-scalar.md#reduction-for-p-384), the conditional subtraction of $p$ that ends a reduction, only if it is accurate to roughly $2^{-256}$. A chosen input point can bring an unreduced sum into the range where the lazy addition, which subtracts $p$ once if the sum carries, fails. The counted routines, written in Python, run on random and extreme limbs, with results checked against integer arithmetic and operations counted as they execute. `sh run.sh` fills [out/](out/).

## P-521: word products against additions

[p521.py](p521.py) computes the nine columns of a product, each a sum of limb products whose weights agree once $2^{522}$ is replaced by 2. A word product counts as two operations, an addition of words as one, and an addition of 128-bit sums as two. In the table, *operands* counts the sums, differences and small multiples of words that prepare the factors. A *block* is one of the three-limb by three-limb products into which a method splits the multiplication, namely six 3 × 3 Toeplitz blocks times three-limb vectors or the five products of Toom-3. Schoolbook makes no such split; all of its 128-bit additions are listed under sums inside blocks.

| method | operands | products | sums inside blocks | joining the blocks | total |
|---|--:|--:|--:|--:|--:|
| schoolbook, 81 | 8 | 162 | 144 | 0 | 314 |
| Toeplitz, 54 | 28 | 108 | 72 | 36 | 244 |
| nested Toeplitz, 36 | 66 | 72 | 72 | 36 | 246 |
| Toom-3, 45, divisions by 2 and 3 not counted | 40 | 90 | 60 | 64 | 254 |
| Toom-3, 45, six times the product | 52 | 90 | 60 | 94 | 296 |
| [Toom-3 transposed](../alternatives-fields/out/scalar.txt), 45, six times the product | 80 | 90 | 60 | 48 | 278 |

Compared with the form with 54 products, the nested form saves 36 operations in products and adds 38: 18 differences in the vector operand and 20 sums in the matrix operand, with the sums of neighbouring entries computed as sliding windows. With the sums for each block computed separately, the nested form adds 48. The timed [test kernels](../../09-field-scalar.md#further-reductions-in-the-number-of-word-products), loops without calls whose instruction schedules come from searches of equal effort, compute the sums that way and also need wider carries, for a total of 60 added operations ([output](../field-counts/out/nested.txt)). With sums shared between blocks, the two forms differ by two operations, and the counts give no bound for any other arrangement. When the matrix operand is given, the nested form needs 207 operations and the form with 54 products needs 225.

Toom-3 is taken over $ℤ[u]/(u^3-2)$, $u=t^3$ with $t=2^{58}$, so that each of its five products has three columns with the reduction included. It evaluates at $0,1,-1,-2,\infty$ and interpolates in eight additions. Compared with the 54-product form, it saves 30 operations in products and their sums but needs 40 more for operands and joins before any division by 2 or 3 is counted. Returning six times the product removes the divisions but requires further additions. In the transposed form the interpolation falls on the single words of the matrix operand; when that operand is known, it comes to 213 operations.

## P-384: links of carry chains

[p384.py](p384.py) counts additions and subtractions of words, both with and without carry. A *link* is one such operation. The 15 cross products $a_ia_j$, $i<j$, of a square can be summed in *layers*, five groups of products whose two-word results lie side by side without overlap, each after the first added to the total by one carry chain. Alternatively they can be summed in *rows*, the products of one word $a_i$ with all higher words, each row summed on one chain and then added on another. Layers use 24 links and rows 28. None of the chains produces a carry out, since each one ends in the high word of a product and that word is bounded by $2^{64}-2$.

## P-384: the final correction and unreduced sums

Let $\delta=2^{384}-p$. An integer $q$ leaves $x-qp$ in six words exactly if $x/p-1-\delta/p<q\le x/p$. Let $q=\lfloor x/p-\varepsilon\rfloor$ come from an estimate that is low by $\varepsilon$. It is one too small whenever the fractional part of $x/p$ is below $\varepsilon$, and the remainder then fits only if that fractional part is below $\delta/p$. So the estimate replaces the correction only for $\varepsilon\le\delta/p\approx2^{-256}$.

For $a+a$ the lazy addition is correct if and only if $2a<2^{384}+p$, which fails for the top $(\delta-1)/2=2^{127}+2^{95}-2^{31}$ values ([Lean](../../../proofs/NistP/Field/ScalarMore.lean)). An unreduced sum $p+r$ falls in that range if its residue $r$ lies between $\delta/2$ and $\delta$. For a sum such as $x+y$ of the coordinates of an input point, the line $x+y=r$ intersects the curve in the roots of a cubic. [p384.py](p384.py) finds a point with $x+y=2^{384}-2$.
