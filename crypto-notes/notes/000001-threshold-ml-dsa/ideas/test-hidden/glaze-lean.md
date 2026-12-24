# Approximate norm proofs for Glaze

Below is an idea for shrinking the proofs in [Glaze](glaze.md), written for readers who already know that design. Glaze proves that a committed vector has small integer entries. The proposal is to prove instead that the vector is short, allowing its entries to be fractions over a small common denominator. We explain why Glaze's security reduction works with this weaker statement, which parts of the statement must change for it to remain sound, and what it saves.

The signers in Glaze decide jointly whether a response may be released. To that joint test each signer contributes one number, its *score*, along with a proof that the score is correct. Every signer checks the proofs of the other $`T - 1`$ before a response is released, and those proofs account for most of what a signer downloads. The proposed change would make one part of each proof smaller.

## The statement in Glaze

Two vectors go into a score. One, the *key vector* $`\mathbf{k}`$, is derived from the signer's key and the challenge. The other, the *direction* $`\mathbf{a}`$, has 257 entries, and the signer commits to it before a joint coin is drawn. The coin picks a random rotation, and $`\tilde{\mathbf{O}}`$ is that rotation after scaling and rounding to integers. The score comes from the inner product $`\langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle`$.

The proof must show that $`\mathbf{a}`$ has length at most $`\mathsf{r} = 2^{12} + 5 = 4101`$: an honest direction is a unit vector scaled by $`2^{12}`$ and rounded to integers. The proof works modulo a 44-bit prime $`P`$. Modulo $`P`$, the claim is the equation $`\lVert\mathbf{a}\rVert^2 + \mathrm{gap} = \mathsf{r}^2`$ with a small gap.

The equation does not exclude long vectors, since their squared norms can wrap around the modulus. Glaze keeps them out with a digit decomposition. Each entry is written as four digits in $`[-4, 4]`$, and a polynomial of degree 9 that vanishes on those nine values checks each digit. The digits fill $`4 \cdot 257 = 1{,}028`$ witness entries, about half of the witness.

## Why integrality is not needed

The digit decomposition proves more than the security reduction needs. The reduction extracts the direction of a cheating signer once the commitments are in and before the coin is drawn. After that, the random rotation maps any fixed vector, with any entries at all, to a uniformly random direction. The reduction therefore works with any real vector of length at most $`\mathsf{r}`$, and for it a vector with rational entries is as good as one with integer entries.

The relaxed statement is built on this. The entries of $`\mathbf{a}`$ are committed directly, without digits, and all that is proved is that they form a short vector, possibly one of fractions with a small common denominator.

## A masked random projection in place of the digits

First the prover commits to a short mask $`\mathsf{y}`$ of $`m`$ entries. A matrix $`\mathsf{G}`$ with $`m`$ rows and Gaussian entries is derived from a hash of all the commitments. Next, the prover sends

```math
\mathsf{z} = \mathsf{y} + \mathsf{G}\mathbf{a}.
```

The $`m`$ linear equations that define $`\mathsf{z}`$ join the statement, and the verifier checks that $`\mathsf{z}`$ is short. If $`\mathbf{a}`$ is long, the check fails: the product of each row with it is close to uniform modulo $`P`$.

Each row has an independent chance of detecting a long vector. A row with coefficients in $`\lbrace -1, 0, 1\rbrace`$ detects it with probability one half. Such a row contributes one bit, and more than 200 of them would be needed. Wide Gaussian coefficients make a row worth several bits, except against vectors with rational entries.

Modulo a prime, a fraction is a residue like any other, and usually a large one. If $`\mathbf{a} = \mathbf{a}'/d`$ with $`\mathbf{a}'`$ a short integer vector, the product of a row with $`\mathbf{a}`$ is close to zero whenever $`d`$ divides its product with $`\mathbf{a}'`$, which is the case for one row in $`d`$ (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-lean-residues-dark.svg">
  <img src="../../figures/glaze-lean-residues.svg" width="640" alt="Projections of short integers always land near zero modulo P, those of a short vector over three land near zero one time in three, and those of a long vector land anywhere.">
</picture>

**Figure 1.** Projections modulo $`P`$ of a short integer vector, a short vector with denominator 3 and a long vector. The best choice for a cheater is a fraction with a small denominator. Each dot is one row of the unmasked test, and the accepting band is drawn much wider than the one in use.

The test proves, then, that $`\mathbf{a}`$ is short over some denominator at most $`d_{\max}`$. The number of rows sets the soundness error, which is about $`(d_{\max} + 1)^{-m}`$: the probability that a vector over the next denominator passes all $`m`$ rows. For the hash-based proofs at $`d_{\max} = 3`$, 101 rows take the error below $`2^{-200}`$ ([Table 1 of the proof](../../proofs/glaze-lean.md#2-the-test-of-shortness)). The test does not stop vectors over the denominators 2 and 3, and the rest of the statement must remain sound for them; the next section discusses this.

The vector $`\mathsf{z}`$ must not reveal the direction of an honest signer. To that end the prover repeats the projection, each time with a fresh mask, until rejection sampling leaves $`\mathsf{z}`$ distributed as a Gaussian. A repetition adds no round: the matrix is derived from a hash.

## Soundness for rational directions

If the two sides of an equation modulo $`P`$ cannot differ by $`P`$ or more, the equation holds over the integers as well. For a direction $`\mathbf{a}'/d`$, we clear the denominator and ask whether both sides stay below $`P`$.

The norm equation poses no problem. With the denominator cleared it becomes $`d^2(\mathsf{r}^2 - \mathrm{gap}) = \lVert\mathbf{a}'\rVert^2`$. Neither side reaches $`P`$, which is enough for the equation to hold over the rationals.

The inner product has less headroom. It is a large integer, and only its high part $`n_1`$ enters the score. The proof decomposes it as

```math
\langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle = Dn_1 + n_0 ,
```

with $`D`$ a fixed divisor and $`n_0`$ the remainder. In Glaze the two sides of this decomposition together already reach $`0.97P`$ ([Table 8 of Glaze's proof](../../proofs/glaze.md#fixed-point)). Multiplying them by a denominator $`d`$ would make them wrap.

Such a wrap is not a small error. Scores are natural logarithms, in nats, and an honest score varies by something like a tenth of a nat. Once the decomposition wraps, the score is off by whole nats and the joint test stops working.

The fix is to keep a margin below $`P`$. The key vector is encoded as integers at a certain scale. For the hash-based form (see below), the relaxed statement works at a coarser scale and confines $`n_1`$ to an exact range. The range is chosen so that, for a denominator of 3, three times the decomposition is still below $`P`$. The forms based on vector OLE obtain their margin another way, also covered below. Either way, a rational direction that passes is unable to prove any score other than its true one.

For the hash-based form the range is exactly tight, with three times the decomposition reaching $`0.998P`$ ([Lemma J3](../../proofs/glaze-lean.md#3-the-relation)). The value $`n_1`$ is accordingly written as 21 ordinary bits and a top bit of lesser weight, so that the range ends exactly at the required point. If the top bit were an ordinary one, or if the old range were kept with the new test, a rational direction could prove a false score.

## What it would save

Relative to Glaze's statement, the relaxed one would do without the 1,028 digit entries of the direction. Once the remaining ranges are written in bits, the polynomials that the proof checks would have degree 2, down from 9.

The key offers another saving. The key vector is built from a ring element $`\kappa`$ of the key, and Glaze repeats the digit decomposition of $`\kappa`$ in each of its hash-based proofs. Glaze precomputes material for many attempts and holds it in a *pool* made up of blocks. In the relaxed form, $`\kappa`$ is represented by its evaluations at the roots of $`X^{256} + 1`$ modulo $`P`$, where multiplication is entrywise. Its range is proved once, on a designated block of the pool called the *key block*. Four random linear combinations under a fresh mask then bind all the other blocks to that block.

Glaze's two kinds of proof can both use the test. The *hash-based* form takes its challenges from a hash. In the two forms *based on vector OLE*, one pairwise and one shared, the signers precompute correlations with one another. This puts LPN and MLWE for oblivious transfer among the assumptions. In these forms the rotation is divided into a high and a low part that are decomposed independently, leaving headroom for denominators up to 32 ([Lemma J3](../../proofs/glaze-lean.md#3-the-relation)). Of the two kinds, the hash-based form benefits more from the test.

Apart from this, the rounds and assumptions are the same as in Glaze. [Glaze with commitments by one sample](glaze-lasting-samples.md) uses this test in its short proofs. It works without LPN, with a long-lived preprocessing key and with signer records that are never rolled back. With a fixed signer set, that key makes pools unnecessary.

## Limitations

A mask must not be used twice. Seven verifiers who each get a proof made with the same mask $`\mathsf{y}`$ can together [reconstruct the direction](../../code/calc/variants/glaze_lean_toy.py) up to its sign. When one mask is reused for the random linear combinations of 33 key blocks, $`\kappa`$ [can be computed](../../code/calc/security/attacks-glaze-lean-rules.py) by linear algebra.

The form is chosen at key generation and cannot change later. When a key is dealt it is checked at the scale of its form; one dealt for Glaze's statement cannot later be used with the relaxed statement.

Since the rejection loop touches secret values, each of its iterations must run in constant time, and those it discards must be erased.

Glaze's limitations are all inherited, chief among them the exponential growth in $`T`$.

## Credit

The approximate range proof of [Lyubashevsky, Nguyen and Plançon](../../references.md#lnp22) (sections 2.4 and 5.1, Figure 9) takes the form of a masked random projection with rejection. It continues a line of work by [Baum and Lyubashevsky](../../references.md#bl17), Lyubashevsky, Nguyen and Seiler ([2020](../../references.md#lns20), [2021](../../references.md#lns21)), [Baum and Nof](../../references.md#baum-nof20) and [Gentry, Halevi and Lyubashevsky](../../references.md#ghl22). Its hidden sign draws on [BLISS](../../references.md#bliss).

Sharp [[Couteau, Goudarzi, Klooß, Reichle 2022](https://eprint.iacr.org/2022/1153), Definition 3.1, Theorem 3.3, sections 6.1 and 6.1.1], which follows [Couteau et al. 2021](../../references.md#cklr21), contains wide coefficients, a common denominator, and the observation that the strongest cheating strategy is a fraction whose denominator is small. Within a generic proof system, Sharp already substitutes masked sums for bit decompositions.

The soundness argument for the test mirrors the small-ball bounds of [Rudelson and Vershynin 2008](https://arxiv.org/abs/math/0703503), which, in the tradition of Halász, go through a least common denominator. Modulo a prime, [Luh, Meehan and Nguyen 2021](https://arxiv.org/abs/1907.02575) (Definition 4.2, Theorems 4.4 and 4.11) prove the analogous bounds for random signs, with implied constants where the denominator enters. Their Remark 4.9 generalises Theorem 4.4 to other balanced coefficients. The bound applied here, [Lemma J1](../../proofs/glaze-lean.md#2-the-test-of-shortness), comes with explicit constants, and wide Gaussian coefficients help it.

Elsewhere in the note, [Pingo](pingo.md) checks secret-shared inputs assuming an honest majority. Its variant with dealing, [dealt Pingo](pingo-wider-check.md#proving-that-values-are-short), makes the same observation, that a score tolerates a rational direction. It views values as fractions with denominator 12 and needs a prime of 80 bits.
