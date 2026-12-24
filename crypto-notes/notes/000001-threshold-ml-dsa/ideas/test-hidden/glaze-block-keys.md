# Glaze with a key on two blocks

The way of sharing Glaze's key given on this page sharply lowers the cost of its set-up when all signers but one may be corrupt. Signing gets heavier to compensate, with more attempts and more bytes in each signature. The page draws on [Glaze](glaze.md) and [Glaze on ML-DSA-87's verifier](glaze-87.md).

In Glaze, a signer masks its part of the key with a narrow nonce. That part is not all of the signer's share of the key. Groups of up to three parties hold seeds jointly and derive noisy estimates of shares from them, and a signer masks and tests only the part left over, its *rest*, which equals its share minus a combination of these estimates. Wider rests make the joint test fail more often: the count of attempts, where an attempt means one nonce used with one challenge, is exponential in the rest's length.

Glaze keeps rests narrow by sharing the key in *replicated pieces*. Each set of $`T - 1`$ parties has a piece, held by all parties outside the set, and so no coalition of $`T - 1`$ holds every piece. At 17 of 25 a party holds the piece of each set of 16 that excludes it, and these sets number $`\binom{24}{16} = 735{,}471`$. Prior to any use of the key, every party also performs the *key check*, testing the same number of vectors, one for every set of 17 it may join. Of everything in Glaze's set-up, this check costs the most.

A key on two blocks divides the parties into two blocks once, and these stay fixed; at 17 of 25 they could have 12 and 13 members. The key is shared inside each block. (On this page a block means a set of parties; Glaze's block of attempts is a different thing.) A party's part is then determined by one thing only: which members of its block sign with it. For each subset of the other members of its block it holds at most one part, so in a block of $`N_b`$ a party has at most $`2^{N_b - 1}`$ parts. At 17 of 25 a party ends with [at most 3,797 vectors](../../proofs/glaze-block-keys.md#1-the-class-and-its-least-factor), down from 735,471, and the key check is correspondingly smaller. The downside is that rests have about twice the variance, for reasons the next section explains.

The scheme that uses the key is Glaze on ML-DSA-87's verifier. Unmodified FIPS 204 ML-DSA-87 checks the signatures under a *narrower key*. In format this is a category-5 key, but its security level is estimated to be that of ML-DSA-65. This aims at something other than a signature for ML-DSA-65's verifier proper.

## Construction

The *level* of a signer set is the pair of counts of its signers in the first and the second block. (It has nothing to do with Glaze's level $`\Lambda`$.) Each level has a sharing of the key specific to it.

For illustration, look at 3 of 4 with blocks $`\lbrace 1, 2\rbrace`$ and $`\lbrace 3, 4\rbrace`$. Any three signers divide between the blocks either two and one or one and two, giving the two levels $`(2, 1)`$ and $`(1, 2)`$. The key at level $`(2, 1)`$ is $`x + y`$, with $`x`$ split into $`x_1`$, which party 1 holds, and $`x_2`$, which party 2 holds, and with a complete copy of $`y`$ at each of parties 3 and 4. With party 3 or party 4 added, parties 1 and 2 hold all of the key. Level $`(1, 2)`$ swaps the roles of the blocks and uses new values: at this level the key is $`x' + y'`$, parties 1 and 2 each hold $`x'`$, and $`y'`$ is split into $`y'_3`$ for party 3 and $`y'_4`$ for party 4. A signer's part depends only on which members of its block sign.

The coalition $`\lbrace 1, 3\rbrace`$ has one party in each block. Holding $`x_1`$ and $`y`$ at level $`(2, 1)`$, it knows the key up to $`x_2`$. At level $`(1, 2)`$ it has $`x'`$ and $`y'_3`$, and the key is known to it up to $`y'_4`$. The coalition now has two hints on the same key, each of them off by one piece that the coalition cannot see. If $`x_2`$ and $`y'_4`$ are independent, taking the mean of the two hints leaves half as much variance hidden as one hint does. Hiding the same amount then needs wider rests, and that is the loss.

Beyond the example, every level shares the key afresh as a sum with one summand in each block. When a level has $`T_1`$ signers in the first block and $`T_2`$ in the second, its replicated pieces are those for $`T_1`$ of $`N_1`$ in the first block and for $`T_2`$ of $`N_2`$ in the second. A coalition collects a hint from every level.

With 17 of 25 and blocks of 12 and 13, the first block contains from 4 to 12 signers. Fewer than 4 is impossible, since the second block supplies at most 13. That makes nine levels and nine hints. Limiting the loss means correlating the levels, building them from overlapping pieces, so that each extra hint largely repeats what the coalition already holds.

## Comparison with replicated pieces

The key cannot be known to a coalition of the other $`T - 1`$ signers, for whom it retains some variance. The *factor* is the ratio of a rest's variance to this remaining variance of the key.

The comparison covers linear Gaussian sharings with exact sums. In such a sharing every part is a linear combination of Gaussian pieces, and for any signer set the parts sum precisely to the key. Replicated pieces nearly reach the least factor attainable by any sharing of this kind ([Table 1 of the proof](../../proofs/glaze-block-keys.md#1-the-class-and-its-least-factor)).

If each part may depend only on the signers in its block, the smallest factor of such a sharing is the *least factor on two blocks*, found as the optimum of a convex program. At 17 of 25 this value is roughly double that of replicated pieces ([Theorem 1 and its table](../../proofs/glaze-block-keys.md#1-the-class-and-its-least-factor)). Uneven blocks bring only a small gain over even ones.

At the opposite end, [recursive sharing](../../proofs/lower-bounds/local-nonce-sharing.md#5-short-sharings-held-or-virtual) keeps halving each block. This leaves each party with many fewer vectors and gives an even larger factor. The two-block case is this recursion halted after its first cut.

## Key generation without a dealer

In the best two-block sharing, the pieces are drawn with correlations across levels, something only a dealer can do. Dealerless key generation instead derives pieces from seeds, and these are independent. The correlation is restored, and the key kept secret, by three mechanisms.

**Weights.** Within a single block, if $`u`$ of the block's parties lack a piece, the first levels to need it are those with $`u + 1`$ signers from the block, because some signer among them then holds it. It is also held at levels with more signers from the block, and it enters those levels with a smaller public weight. In the block of 12, for example, a piece missing from four parties counts with full weight at levels having five signers in that block, and with a weight of roughly a fifth at levels having six. Because the same pieces appear in several levels, those levels become correlated.

**Fraction and differences.** Once weights are applied, the nine level sums are no longer equal, and they are not integers either, because the pieces sit on a grid finer than the integers. The key is taken to be the integer part of the sum at the first level. Key generation opens each contribution under masks of its own, and all of them, with the image of the key, under a single commitment. One mask over all differences would give the key to 10 of 25 parties that only listen, and a fraction chosen after the image opens would give a forgery. What it opens are two kinds of public correction. One is the *fraction*, the fractional part of the first level's sum. The other is a *difference* for every level except the first, given by that level's sum minus the first level's. Signers respond for the sum of their level. The coordinator takes the summed response, subtracts $`c`$ times the sum of the fraction and that level's difference, and obtains the response for the key itself.

**Level noise.** Opening the fraction and the differences exactly would reveal the key. Within a fixed block, some pieces are lacked by $`u`$ parties and also missed by a given coalition. Once the differences and the fraction are known, the sum of these pieces equals a known value plus a rational multiple of the key, and the denominators of that multiple grow as the weights multiply from level to level. The hidden sum is also constrained to lie on the grid of the pieces. For instance, when $`s/8`$ plus a known number has to be an integer, $`s`$ is known modulo 8. At 17 of 25, constraints like these pin down the key modulo [2<sup>15</sup> or more](../../code/calc/variants/block_keys_key.py). For this reason every seed additionally produces a *level noise*, with a width of ten steps of the pieces' grid, drawn on a finer grid and added to the sum of a single level only. This noise obscures the grid positions of the hidden sums and increases a rest's variance by [well under one percent](../../code/calc/variants/block_keys_key.py).

Glaze's masks and tags need one more change. Their keys come from seeds that pairs of parties share. Since parties in different blocks have no seed in common, every pair of parties, inside a block or across the two, receives a key of its own.

## Security

The argument proceeds as Glaze's does. The adversary is given all the estimates behind the rests, all the differences and the fraction. Since the corrupt parties are one fewer than the signers, at each level the signers outnumber the corrupt members in exactly one block. In that block the level has a piece and a noise that stay hidden, and the noises smooth out the grid of the pieces.

Conditioned on all that is revealed, the sum at the first level is then a discrete Gaussian on the fine grid, whose integer part is the key. According to [the estimate beside Theorem 5](../../proofs/glaze-block-keys.md#4-the-theorem), when the key is dealt or key generation is run a single time, the whole bound stands roughly 5 bits above ML-DSA-65's security level, as on replicated pieces. The proofs at 192 bits set this margin and the key does not: the sum is at least as wide as a key of widths $`(1.0, 0.663)`$, whose price lies well above that level. The engine's term of $`2^{-65.7}`$ at $`2^{64}`$ runs stands beside the margin. That estimate applies the bound beyond the theorem's cap of $`2^{180}`$ hash queries, a cap that [is not lifted for this key](../../proofs/hash-query-cap.md#6-limits). Because a factor in the bound counts the runs of key generation, each doubling of their number lowers the margin by roughly one bit. How the 16 corrupt parties are divided between the two blocks makes no difference to this.

In Glaze's games the key enters through this property of the first sum, the sum of the honest rests, the public key, the key check, the draws of the key, the pair keys and the key with which each party hedges its random bytes. In the last step of these games the key becomes an MLWE instance. The fraction is public here, so that step is done with [the embedding built for Rime on a ramp](../../proofs/rime-wider.md#54-embedding-mlwe). The embedding adds real Gaussian values to all samples, including the uniform ones, so that fractions of true samples and of uniform samples are identically distributed.

In the end, the argument about the signature distribution comes down to two assumptions: MLWE with continuous errors and ML-DSA-87's SelfTargetMSIS. The first is on rung 3 of [our ladder of assumptions](../ground/assumptions.md), the rung of MLWE at a distribution other than the standard's. For the mechanism that computes the signature, the assumptions are those of Glaze's mechanism, on rung 4a.

[Theorem 5](../../proofs/glaze-block-keys.md#4-the-theorem) covers 13 of 19 and 17 of 25, for a dealt key and for key generation, on parameter sets with no [centred row](glaze-centred.md); with a centred row it is a sketch, for a dealt key. It holds for exact draws. It also holds for real samplers, provided the programs drawing the samples satisfy a premise. Shares are fractions on a 29-bit scale, which is too fine for the programs in Glaze's crate. At this scale, it is [a conjecture](../../proofs/glaze-block-keys.md#4-the-theorem) that the premise holds for fixed-point programs that divide by the scale last.

## Cost

Wider rests raise the joint test's threshold. As a result, signatures need more attempts than with Glaze on replicated pieces, and more bytes along with those attempts. The number of attempts also grows faster with group size (compare [the rows of this key](../../proofs/glaze-block-keys.md#4-the-theorem) with [Glaze's](../../proofs/glaze.md#larger-rows)). The benefit lies in the key. Each party holds and checks thousands of vectors rather than hundreds of thousands.

The pool does not go away. As with Glaze, each new signer set must prepare a pool of attempts, and a pool is good for a limited number of signatures. This is why the design does not reach [the open goal](../across/open.md#cheap-signing-with-a-dishonest-majority) of many unaided signers signing in kilobytes and milliseconds under one key.

[Unaided Moulin](moulin-unaided.md) copes with the same corruption, keeps the ML-DSA-65 verifier as the standard defines it, and needs few attempts. Glaze's proof says nothing about the two-block key at 17 of 25 once the key is moved to that verifier.

Among related keys, [a small key for a ramp](glaze-small-keys.md) serves an honest majority, and [a key on small groups](glaze-group-keys.md) sends fewer bytes but keeps Glaze's long key check on all sets.

## Limitations

A key's *description* is the public record, fixed when the key is generated, of its blocks and of the level each signer set uses. Two rules on it protect the key, and the proof lists [what breaks without each](../../proofs/glaze-block-keys.md#5-rules-limits-and-open-steps).

The level must be a function of the set. A set of more than $`T`$ signers is compatible with several levels, and two honest signers of one block who respond on different levels make a new sum of hidden pieces public. Such a set therefore signs only on the level that the description assigns to it. The only such set that the description admits and Theorem 5 covers is that of all $`N`$ parties.

Each party must test the description against constants in its own code and read the public key from its own store. Any one of the following reveals the key. For the last two, the key has not been derived from the released values:

- a description with the sizes of the blocks swapped under the same constants, which at 17 of 25 leaves no hidden variance against a coalition with 4 members in the first block and 12 in the second;
- a description without level noise, where the grid fixes the key modulo a large power of two with no other input, as was shown above;
- a noise-free estimate, which takes a hidden piece out of a rest, so that the joint test no longer hides this piece and releases reveal it;
- a set listed on a level for which one block is a signer short, such as 11 and 6 signers on the level $`(12, 5)`$: one piece then has no holder in the set, and the fractions of the honest sums on two such sets give the key, which the key check does not prevent.

One cheater can stall a level without detection. If a party opens a false difference for a level during key generation, no honest step uses that difference. From then on, however, sets at that level sign only when that party takes part, and a test signature made with it passes, so the stall escapes notice. Glaze behaves the same way: any one party can come to hold a veto on the whole key.

Blocks are fixed at key generation, and the key is never renewed. A party's long-term keys are used for one description only. Some pieces exist at one party only, so a lost store cannot be rebuilt.

This key inherits Glaze's limitations on this verifier:

- the key is shaped like a category-5 key but lacks its security;
- there is no identification of cheaters;
- a signer that is cloned and answers twice loses its share;
- approval by one honest party makes a message count as approved;
- strong unforgeability, adaptive security and quantum security are open questions for this key.

## Open questions

How small a factor can be reached with a given number of vectors per party remains open. Replicated pieces mark one end, with many vectors and a small factor, and full recursion marks the other, with few vectors and a large factor. The two-block scheme is one point between them; two further points follow.

In the first, a part depends in addition on which parties sign in the other block. When the key is dealt, these terms go beyond the two-block class and attain [a smaller factor with much the same number of vectors](../../proofs/lower-bounds/few-vectors.md#1-sharings-on-few-vectors).

The second has three blocks, in two forms. In one, a part depends on the signers of its own block and, for the other blocks, only on how many sign in each. In the other, the blocks are taken in a cycle and a part depends also on the signers of the next block. At 17 of 25 [neither form does better than two blocks](../../proofs/glaze-block-keys.md#1-the-class-and-its-least-factor). Both have a larger least factor, and the cyclic one needs as many vectors as uneven blocks of 8 and 17, whose least factor is smaller.

## Related work

Cutting into halves, with a sum for each pair of counts, is one step of a recursion that [Desmedt, Di Crescenzo and Burmester, 1994](https://doi.org/10.1007/BFb0000421) run to completion. The scheme [*Hermine*](../../references.md#hermine) runs their recursion on short shares and interprets each partial secret as a hint on the key (section 4.2), the reading we use here. Earlier papers also stop after one cut, with perfect sharings within the blocks ([Brickell, 1989](https://doi.org/10.1007/3-540-46885-4_45); [Farràs et al., 2012](https://doi.org/10.1007/s10623-011-9552-7)).

We model sharings as Gaussian vectors; this is the Hilbert space program of [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411) (section 7). The convexity and the averaging are those of [the shortest linear sharing](../../proofs/rime-variants.md#91-the-shortest-linear-sharing). [Rime for larger groups](../test-split/rime-wider.md) is the source of the estimates, the grid and the fraction, and the posterior used there is that of [Espitau, Niot and Prest, 2024](https://eprint.iacr.org/2024/959) (section 3.5, Lemma 1). An opened difference that the coordinator corrects turns up again in [a key move by a difference](pingo-key-moves.md#moving-the-key-to-a-new-committee).
