# Margins of limbs

This page looks at two margins in the limb arithmetic of [this note](../../../README.md) on fast constant-time P-384 and P-521. On P-521, a product can be *recombined* from the words of six smaller products and a multiple $kp$ of $p$. There $5p$ is the least multiple of $p$ that keeps every limb of a recombined product nonnegative; this is proved in Lean and below, and random tests do not show the failure at $4p$. On P-384 in double precision, [offset limbs](../../10-field-vector.md#offset-limbs) keep each limb product inside a known binade. Six doubling loops among the [test kernels](../../../bench/ablations/vector/README.md) use them, and in these loops the least margin, computed from operand ranges, is 0.7% of the lower end of the binade. [run.sh](run.sh) regenerates the output.

## The multiple of p in a recombined product

In the recombined form ([chapter 9](../../09-field-scalar.md#passing-columns-to-the-vector-unit)) a limb of a product is a signed sum of low words, a signed sum of high words and a limb of $kp$, where each low word is in $[0,M]$ with $M=2^{58}-1$. The low word of a column of limb products is its low 58 bits, and the high word is the rest. The limbs of $p$ are $M$, except limb 8, which is $M'=2^{57}-1$. The least $k$ that keeps every limb nonnegative on all operands is 5 ([Lean](../../../proofs/NistP/Field/OpenProduct.lean)). Each factor is split into three pieces, piece $i$ holding limbs $i$, $i+3$ and $i+6$. The six small products that supply the words are the $P_i$, which multiply piece $i$ of one factor by piece $i$ of the other, and the $P_{ij}$, which multiply the sum of pieces $i$ and $j$ of one factor by the corresponding sum of the other.

*The high words sum to at least zero.* Each column of $P_{ij}$, a sum of limb products whose weights agree once $2^{522}$ is replaced by 2, equals the corresponding columns of $P_i$ and $P_j$ plus nonnegative cross terms. Moreover, $\lfloor (x+y+z)/2^{58}\rfloor\ge\lfloor x/2^{58}\rfloor+\lfloor y/2^{58}\rfloor$.

*The low words total at least $-2M$ ($-4M$ at limb 0).* Every limb subtracts two low words. At limb 0 the pair comes, doubled, from the column of weight $2^{522}$, which is 2 modulo $p$.

Hence $kM\ge4M$ and $kM'\ge2M$ suffice. Limb 8 calls for $k=5$, since $4M'=2M-2$. Both bounds are reached. With $t=2^{58}$, the operands $a=t+t^5$, $b=2t^4+Mt^5+Mt^7$ leave $(k-4)M$ in limb 0, while $a=1+t^5$, $b=2t^3+Mt^5+Mt^6$ leave $kM'-2M$ in limb 8, equal to $-2$ for $k=4$.

[multiple.py](multiple.py) runs the recombination on these operands ([output](out/multiple.txt)). [random.cpp](random.cpp) tallies failures over random operands, with 28 out of $2^{30}$ products for $3p$ and none for $4p$ ([output](out/random.txt)).

The mulx [backend](../../../code/small/MACHINE.md#backends) forms the same six products on limbs of 58 bits each. Its multiplication adds $16p$ ([mulx521.go](../../../code/small/gen/mulx521.go)). The [routine](../../../code/small/MACHINE.md#routines) for $[k]P$ beside it adds $12p$ to each product, and it adds to each sum the multiple that the other terms of that sum need ([open521.go](../../../code/small/gen/open521.go)). The generator stops unless every limb that is carried fits in a word.

## Products inside their binades

Two fused multiply-adds split the product of two offset limbs into a high and a low part without error, provided the product is in a known binade. Six doubling loops among the test kernels for AVX2 multiply in this way, with two levels of Karatsuba. Their innermost middle products multiply differences of limbs, and in these products a constant fixes the binade. The generator of the kernels carries an interval through every operation and rejects a kernel in which a rounded result can leave its binade. For each loop, [binade.py](binade.py) records the least distance of such a result from the ends of its binade, as a fraction of the lower end $2^e$ ([output](out/binade.txt)). The smallest value, 0.7%, occurs in the doubling in the [slope plane](../../02-doubling.md#the-slope-plane).

The [verification routines in floating point](../../../code/small/gen/doubles.go) use signed limbs and a constant for every product, and their generator makes the same check.
