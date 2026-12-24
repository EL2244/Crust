# Rates of rare carries

Code for public data can drop a carry that random values almost never produce, or branch on it, as long as a check catches a miss ([chapter 8](../../08-verification.md#fast-path-and-complete-path) of [this note](../../../README.md) on fast P-384 and P-521). This folder reports the rates for the squarings of the [experiment on square roots](../../../bench/ablations/verification/README.md#square-roots), which are written in [squarings384.h](../../../bench/ablations/verification/squarings384.h) and [squarings521.h](../../../bench/ablations/verification/squarings521.h). The rates apply to random values only. [Chosen inputs](#chosen-inputs) make a root lose a carry in its first squaring.

| squaring | what happens | rate on random values |
|---|---|---|
| P-384, six words, lossy | carry lost | $2^{-32.3}$ |
| P-384, six words, with branches | branch taken | $2^{-64.3}$ |
| P-521, ten limbs of 52 bits | carry lost | $2^{-45.3}$ |

The rates are estimates under a model in which the low bits of the word that a carry leaves are uniform ([out/rates.txt](out/rates.txt)). The first rate was also counted on a processor.

## Method

Such a carry arises when a small number $c$ is added to a word $x$ whose low $w$ bits are uniform and the sum crosses a multiple of $2^w$, an event with probability $c/2^w$. The rate of a squaring is the sum of $\mathrm E\,c/2^w$ over its places.

The two headers mark each place with `RARE(x, c, w)`. [steps.c](steps.c) compiles them so that the places are recorded, with the multiply-adds for P-521 written in plain C. [rates.py](rates.py) runs chains of squarings, each checked against exact arithmetic. Two tests accompany the rates. The first makes the carries frequent by multiplying each $c$ by a power of two, and their count agrees with the prediction; this tests that $x$ is uniform and independent of $c$. In the second, on limbs at their edges, a lossy squaring is wrong exactly when a marked carry arises, which tests that no place is missing, and the squaring with branches is never wrong.

## Derivations

**P-384.** The words of the square are $t_0,\dots,t_{11}$. The reduction has two [folds](../../09-field-scalar.md#reduction-for-p-384), each of which adds three high words, times $2^{384}-p$, to the six words below them. The highest of the three words is $t_{11}$ in the first fold and $t_8$ in the second. For uniform $a$ the top word of $a^2$ has mean $2^{64}/3$, and $t_8$ has mean $2^{64}/2$.

The upper half of that word is added to the fifth of the six words. The lossy form drops the carry out of this sum, at a rate of $(1/3+1/2)\,2^{32}/2^{64}=\frac56\,2^{-32}$. The whole word is also added to the fifth word, and the sum carries into the sixth word with probability $1/3$ or $1/2$. The sixth word overflows only if it is all ones, at a rate of $\frac56\,2^{-64}$. The lossy form drops that carry too, and the other form branches on it. In $2^{38}$ lossy squarings run by [count.py](count.py), 56 carries are lost, compared with 53 predicted ([out/count.txt](out/count.txt)).

The result of either form can be any six words. Code that needs a residue below $p$ can branch on the last correction as well: that correction is due only after a carry out of the top word or when that word is all ones, in the second fold at a rate of $(1/2+1)\,2^{-64}=2^{-63.4}$.

**P-521.** A column of $2x^2$ is a sum of low and high halves of limb products, with factors 1, 2 or 4. In units of $2^{52}$ a low half has mean $1/2$ and a high half has mean $1/4$, or $1/3$ if the product is the square of a limb. The means of the ten columns add up to 115, of which 15 come from the top column. Nine carries are the floors of columns and the tenth is the floor of half the top column, for a total of $100-9/2+15/2-1/2=102.5$. The rate is $102.5/2^{52}=2^{-45.3}$ per squaring, or $2^{-48.6}$ per limb. The form with halves of an element in adjacent lanes has the same columns.

**A guessed carry with a flag.** A chain of doublings and additions provides no check of the result, so a miss needs to be recorded. A carry taken from a column while ignoring the carry that comes into it from below is right exactly if the low part of the column and the incoming carry do not reach $2^w$, a condition that can be tested off the critical path ([Lean](../../../proofs/NistP/Field/Variants.lean), `guess_right_iff`). For a product of ten limbs, one carry chain that starts from the top column's own quotient is exact unless the low 53 bits of that column lie within 36 of $2^{53}$ (`ten_one_chain`), and that happens for a share of at most $36/2^{53}<2^{-47.8}$ of uniform values. A call gathers its tests, including the tests on the table entries it builds, in a flag that forces $Z=0$. This is a count; no code here has such a flag.

## Chosen inputs

[chosen.py](chosen.py) produces a point on each curve whose root loses a carry in its first squaring ([out/chosen.txt](out/chosen.txt)). In both cases $x$ is a root of $x^3-3x+b=a$, where $a$ is the value whose root is taken. For P-384, the top words of $a^2$ are fixed and $a$ is an integer square root. For P-521, the result of the first step $w\mapsto2w^2$ is made to have a limb equal to 0. That limb is the low part of a column plus a nonzero carry, so it has overflowed. When the test of [roots.c](../../../bench/ablations/verification/roots.c) decompresses these points (the P-521 point where IFMA is available), the lossy forms fail the check and the exact root takes over.

Regenerating the output with [run.sh](run.sh) takes seconds and needs a C compiler. The count (`sh run.sh count`) occupies one core for two to three hours.
