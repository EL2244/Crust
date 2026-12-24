# The outer proof of two-layer Moraine

[Two-layer Moraine](moraine-two-layer.md) uses two layers of proof to aggregate many ML-DSA signatures, each under its own key. The inner proofs establish that the signatures verify, and a single outer proof then establishes that the inner proofs verify. Here we show how the outer proof reaches 142 bits per round, with challenges drawn from a 128-bit field and with no proximity conjecture beyond the Johnson bound, in 61 kB counting [the folded claim](moraine-two-layer.md#outer-proof), the one evaluation that it leaves to the final verifier. It extends [the page on proving ML-DSA](proving-mldsa.md).

The outer proof proceeds in rounds, each made up of a message from the prover followed by random challenges from the verifier. The goal is for every round to let a cheating prover through with probability no greater than $`2^{-142}`$. This is the meaning of "142 bits per round". Since the verifier receives only the outer proof, that proof is designed for size. By contrast, the inner proof targets a fast prover and a verifier that is cheap to express as a binary circuit, and it may run to 1 MB. At almost every step the two proofs make opposite choices.

To meet its target in the 61 kB that it occupies together with the folded claim, the outer proof commits fewer words, draws its challenges from a smaller field, and spends prover time on grinding to regain the soundness lost to the small field. The enabling piece is a fold whose error meets the target using only the Johnson bound.

## Keccak by layers

The outer circuit executes the inner verifier, whose work is almost entirely hashing. The inner proof hashes with a sponge over 12 rounds of Keccak. Verifying one inner proof of 1,024 slots calls this hash roughly 10,000 times, arranged as 157 groups of 64 ([parameters](../../specs/aggregate-proof-system.md#10-parameters)).

Proof size is determined by how many words are committed. Here a word means one 64-bit Keccak lane. For SHAKE, the inner proof uses *Keccak with committed rounds*, committing the Keccak state after every round and testing all rounds simultaneously. Done in the outer proof, this would mean 12 states of 25 words each, 300 words per call. The outer proof proves *Keccak by layers* instead, and this commits only 64 words per call:

- 24 input lanes (a 25th is always zero),
- the 25 lanes of the state after six rounds,
- the 15 output lanes that are read.

With the middle state, each call divides into two six-round halves. Six sumchecks, one per round, then work backward through both halves of every call simultaneously, following GKR on many copies of a circuit ([Thaler, 2013](https://arxiv.org/abs/1304.3812), section 7).

Proving hashes this way inside an outer proof appears in [Belling, Soleimanian and Bégassat, 2023](https://eprint.iacr.org/2022/1072). GKR for Keccak is also used by [Hashcaster](https://github.com/morgana-proofs/hashcaster) and [Alloul, 2026](https://eprint.iacr.org/2026/2739), while [leanVM](https://github.com/leanEthereum/leanVM) commits a state every 12 rounds. Note 000012's [batch prover for Keccak](../../../000012-pq-zcash/notes/short-proofs/batch-keccak-prover.md) also works back layer by layer. It commits to the 1,344 input bits of a call, 21 lanes, and to no middle state, where ours commits 64 words and runs six sumchecks over both halves at once.

## Opening the commitment

Both proofs commit to a table of bits, with 64 bits packed into each field element. A ring switch reduces a claim about the table of bits to a claim about the table of packed words ([Diamond and Posen, 2024](https://eprint.iacr.org/2024/504)). The outer proof's sumchecks finish with one claim of this kind, which the *opening* then proves against the commitment.

Following Ligerito ([Novakovic and Angeris, 2025](https://eprint.iacr.org/2025/1187)) and WHIR ([Arnon et al., 2024](https://eprint.iacr.org/2024/1586)), the opening shrinks the table step by step. Each step is termed a *level* and consists of three parts:

1. The table is folded a small number of times. A *fold* combines the two halves of the table into one, with random challenges supplied by the verifier.
2. The reduced table is committed with a lower code rate.
3. A small number of rows from the previous commitment are checked against the new one. Each such *query* adds the row's words and a Merkle path to the proof.

The small table that remains at the end is sent in full as a polynomial. These parts account for roughly 51 of the 61 kB occupied by the outer proof and the folded claim together (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-bytes-dark.svg">
  <img src="../../figures/aggregate-bytes.svg" width="640" alt="Of about 61 kB of the outer proof and the folded claim, 51 kB open the commitment: Merkle paths, rows, the last polynomial, samples and round messages. All other messages take 10 kB. In the mean, openings of this kind cannot go under 39.5 kB on the Johnson bound, or under 20.9 kB on any analysis.">
</picture>

**Figure 1.** How the bytes of the outer proof and the folded claim divide up, in kB. Each part is shown at its largest within the small set of parameters, across statements with one inner proof and 257 to 1,024 keys.<sup>[computed](../../code/calc/aggregate/spec-numbers.py)</sup> The hatched bars show [lower bounds on Merkle openings](../../proofs/merkle-openings.md) in expectation, for tables of uniform words. These bounds apply at the same 142 bits per round, for parameters within these caps: 256-bit digests, fields of at most $`2^{256}`$ elements, 28 bits of grinding (a proof of work, explained below) and codewords of 64 GB.<sup>[proof](../../proofs/merkle-openings.md#6-figures), [computed](../../code/calc/obstacles/merkle-openings.py)</sup>

Since rows and Merkle paths are the largest items, the query count should be kept small. A query reads a row of the previous commitment, folds it with the challenges, and compares the outcome with the new table. A false table passes wherever its codeword happens to agree with that folded row. With fewer queries, each one must catch more, and that calls for a lower rate together with an analysis that tolerates a greater distance from the code.

Two-layer Moraine uses rates as low as $`2^{-16}`$. Our analysis goes as far as the *Johnson bound*, which is the distance up to which a word is proved to have only a short list of codewords close to it. At rate $`\rho`$ the analysis lets a cheater through a single query with probability around $`\sqrt{\rho}`$, which makes a query at rate $`2^{-16}`$ worth about 8 bits ([round errors](../../specs/aggregate-proof-system.md#9-round-errors)). No proximity conjecture beyond this bound is assumed.

## Challenges from a 128-bit field, and grinding

Drawing challenges from $`\mathrm{GF}(2^{128})`$ keeps messages short. A round whose polynomial has degree $`d'`$, however, then errs with probability $`d'/2^{128}`$, which is above the target $`2^{-142}`$.

Grinding, a proof of work, closes the gap. The same device appears in ethSTARK ([Ben-Sasson, 2021](https://eprint.iacr.org/2021/582)). The prover gets a challenge only after finding a short grinding nonce for which some bits of a hash come out zero. A cheater must repeat that work for any fresh challenge it wants. That is how 15 bits of grinding take 15 bits off the error attached to each hash call the cheater makes.

Grinding in the inner proof is confined to the rounds that fall short of the target. In the outer proof, where nearly all rounds fall short, every round grinds except one in each level: the round that draws that level's first samples, defined in the next section.

A proof holds 217 to 238 grinding nonces, 600 bytes or so in total. A nonce grinds 14 to 19 bits, and as many as 27.75 in a round of queries.<sup>[computed](../../code/calc/aggregate/spec-numbers.py)</sup>

Grinding spends prover time to save bytes. For 683 of 1,024 signers on 8 threads, the aggregate is 60.9 kB with 3.1 s spent on the outer proof, or 67.9 kB with 0.55 s spent on it.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup>

## Fold error at the Johnson bound

It is in the folds that the Johnson bound must deliver the full target. Here $`Q = 2^{128}`$ is the size of the challenge field.

The prover enters a fold having committed to two words $`g_0, g_1`$. These are functions on the code's domain that are meant to encode the two halves of the table. For an honest prover these words are codewords, and for a cheater they need not be. Within the Johnson bound, even a cheater's words agree on enough positions with only a short list of pairs of polynomials $`(G_0, G_1)`$. These pairs are the *nearby pairs*, and $`L`$ is the greatest number of them there can be.

Besides the words, the prover has a *running claim*, the value it says the table takes at the verifier's point. For a cheater, no nearby pair is consistent with all the cheater's claims up to this point. Folding maps $`g_0, g_1`$ to a folded word $`g`$ and the claims to new claims on $`g`$. The fold has erred if some codeword near $`g`$ satisfies all the new claims, for the cheater can then carry on like an honest prover.

The standard bound on this probability ([Ben-Sasson et al., 2025](https://eprint.iacr.org/2025/2055), Theorem 4.6) is larger for longer codes. [Dao, Kominers and Thaler, 2026](https://eprint.iacr.org/2026/2056) (Theorem 5.12) give a sharper version at the Johnson bound that holds in any characteristic. Our field has $`Q`$ elements, and over it the sharpened bound in closed form reaches only 83 to 98 bits at our lengths after 16 bits of grinding, well below 142.<sup>[computed](../../code/calc/aggregate/round-errors.py)</sup>

*Sampled affine folds* get the error down to about $`3.5/Q`$ by means of three changes. Any codeword near the folded word $`g`$ either is the fold of a nearby pair or is not, and a codeword of the second kind is *spurious*. The spurious codewords are bounded by the first two changes, while the third refines the count of nearby pairs.

First, the fold uses two challenges $`u, u'`$, with a coefficient that is affine in the domain point $`X`$:

```math
g(X) = (1 + u) g_0(X) + (u + u' X) g_1(X) .
```

There are now $`Q^2`$ pairs of challenges, so an event that pins down both challenges becomes unlikely to the same degree, with probability $`1/Q^2`$. The fold over two challenges is a variant of the affine combiner of [Chiesa, Weissenberg, Yogev and Zheng, 2026](https://arxiv.org/abs/2611.15128). The polynomial challenges of [Frigo and shelat, 2026](https://eprint.iacr.org/2026/2481) are a related construction. In the same spirit, Note 000012 forms combinations of a table's rows with [random polynomials](../../../000012-pq-zcash/notes/short-proofs/reed-solomon-polynomial-multipliers.md) and operates below the Johnson threshold. Its test shows only that the rows are fractions with a small common denominator, which suffices for linear claims.

Second, before the challenges, the verifier takes five *samples*. It draws five distinct points $`\zeta`$ of the field at random, and at each of them the prover states the values of $`G_0`$ and $`G_1`$. DEEP-FRI ([Ben-Sasson et al., 2019](https://arxiv.org/abs/1903.12243)) uses the same step. After folding, the stated values become five values that any surviving codeword must agree with. For all but a negligible fraction of choices of the points, a spurious codeword matching all five exists for fewer than $`1.5Q`$ challenge pairs ([Lemma 4](../../proofs/aggregate-rounds.md#3-one-affine-fold-with-five-samples)). BEEP ([Bloemen and Garreta, 2026](https://eprint.iacr.org/2026/2930), Theorem 5.3) brings the two changes together and proves an error bound of $`2/Q`$ for an affine fold.

Third, the samples sort the nearby pairs. Suppose that at a sample point $`\zeta`$ a pair differs from the stated values by $`(e_0, e_1) \ne (0, 0)`$. Its fold then matches there only if $`(1 + u) e_0 + (u + u'\zeta) e_1 = 0`$, a linear equation in $`(u, u')`$. Mismatches at two samples lead to two such equations. These fix both challenges if the verifier rules out $`u = 1`$, the value at which $`1 + u`$ is zero in a binary field. A nearby pair with mismatches at two samples or more survives for one challenge pair at most.

The pairs still to account for match four or five samples. Distinct nearby pairs seldom agree at random points, and the upshot is that at most one pair does. For a cheater, this pair fails the running claim. Its fold satisfies the new claim only at challenge pairs where a non-zero polynomial of degree 2 in $`(u, u')`$ vanishes, and there are $`2Q`$ or fewer of these.

Of the $`Q^2`$ challenge pairs, the bad ones come from three sources:

- $`2Q`$ from the nearby pair that matches the samples,
- at most $`L`$ from the other nearby pairs, one apiece,
- $`1.5Q`$ from spurious codewords.

Adding them up, the fold errs with probability about $`(2Q + L + 1.5Q)/Q^2`$ (Figure 2). With the list of nearby pairs far shorter than the field, this is about $`3.5/Q`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-fold-dark.svg">
  <img src="../../figures/aggregate-fold.svg" width="640" alt="Five samples sort the candidates before a fold. At most one pair of codewords matches four or more samples, and it survives for at most 2Q challenge pairs. Each other pair survives for one challenge pair, and spurious codewords for under 1.5Q.">
</picture>

**Figure 2.** Where the bad challenge pairs of a sampled affine fold come from. In two-layer Moraine the list of nearby pairs runs to as many as [71,481 entries](../../proofs/aggregate-rounds.md#7-the-pinned-parameters), but only one of them survives for many challenges.

On top of 16 bits of grinding, the Johnson bound suffices for a fold to reach $`2^{-142}`$.<sup>[Lean](../../lean/Aggregate/Outer/Main.lean#L43 "Aggregate.Outer.rounds"), as [read here](../../proofs/aggregate-rounds.md#3-one-affine-fold-with-five-samples)</sup>

The gap is closed by the third change. A count that instead charges the running claim to every nearby pair reaches 127 to 135 bits after the same grinding, which puts the gain from sorting by samples at 7 to 15 bits.<sup>[computed](../../code/calc/aggregate/round-errors.py)</sup> The sorting step is a variant of Lemma 4.5 of STIR ([Arnon et al., 2024](https://eprint.iacr.org/2024/390)). For related work, see [Frolov et al., 2026](https://eprint.iacr.org/2026/3053).

## Use in flat Moraine

This opening reappears in [flat Moraine](aggregate.md#flat-moraine), which proves the signatures in one proof. There the proof is 101 kB at 683 of 1,024 signers. Spending twice the proving time brings it down to 94 kB.<sup>[measured](../../benchmarks/designs/moraine-flat.md)</sup>

A larger field might seem necessary for one piece of the flat proof. That piece is the [link in the exponent](proving-mldsa.md#linking-bits-to-integers-in-the-exponent), whose bases need to come from a field of $`2^{256}`$ elements. All the same, the rounds of the link can draw their challenges from the 128-bit subfield, and a random linear map can shorten the values they send.<sup>[proof](../../proofs/aggregate-rounds.md#11-the-flat-proof-at-category-1)</sup>

## Limitations

- The security level, category 1, is lower than that of ML-DSA-65. Rounds of $`2^{-142}`$ and 256-bit digests [match AES-128](aggregate.md). Starting at $`2^{115}`$ classical calls, collisions of these digests become the larger term ([margins](../across/margins.md)).
- The bound is valid for a random oracle. As implemented, the outer hash is SHA-512 in a prefix-free framing, with the statement as its key. For the inner hash there is no oracle model, and the aggregate assumes instead that [a game on the inner hash](moraine-two-layer.md) is hard. [Our ordering of assumptions](../ground/assumptions.md) puts this assumption on rung 4b: it lacks any known reduction to a studied problem.
- There is not much left to gain at the Johnson bound. The opening is 51 kB. Take tables of uniform words within the caps of Figure 1. On average, an opening of this kind built on the Johnson bound can save under 12 kB of that, and for an arbitrary analysis the bound is 20.9 kB.<sup>[proof](../../proofs/merkle-openings.md#6-figures)</sup> These bounds leave aside any relations between words that the circuit forces. Using tests that extract fractions, and assuming no proximity conjecture, Note 000012 [passes the Johnson bound in binary fields](../../../000012-pq-zcash/06-short-proofs.md). Polynomial multipliers bring its final proof down from 66 kB to 60 kB, and [projected quotients](../../../000012-pq-zcash/notes/short-proofs/projected-quotient-testing.md) bring it down to 29 kB. Those proofs concern other circuits and are sized for 132 bits, ours for 142, so their lengths cannot be compared directly with ours.
- The extractor, a list decoder, adds its size to that of [each reduction](../../proofs/aggregate.md#5-two-layers). Lean caps the count of field products that it computes, over all 52 outer systems at 142 bits a round.<sup>Lean ([count](../../lean/Aggregate/Decoder/Main.lean#L9 "Aggregate.Decoder.written"), [cap](../../lean/Aggregate/Decoder/Main.lean#L11 "Aggregate.Decoder.atForms"))</sup> With around $`2^{15}`$ gates for each product,<sup>[estimated](../../proofs/aggregate-costs.md#1-model)</sup> the decoder has under $`2^{95}`$ gates.

## Credits and further details

More credits, for the code of the commitments and for challenges drawn from a subfield, are in [the proof of the round errors](../../proofs/aggregate-rounds.md). The same proof also contains the lemmas on folds, a table of all rounds, and an account of what Lean covers. The [specification](../../specs/aggregate-proof-system.md#7-the-verifier) spells out the verifier's steps. [Appendix A of the aggregate's proof](../../proofs/aggregate.md#appendix-a-extraction-from-a-compiled-proof) derives the extraction error from the round errors.
