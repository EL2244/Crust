# A narrower key for Glaze

We give a key for Glaze on ML-DSA-87's verifier that is narrower than the key Glaze uses with that verifier. We also change one step of the security proof, so that the proof does not lose what the narrowing gains. The starting points are [Glaze on ML-DSA-87's verifier](glaze-87.md) and [the joined form](glaze-joined.md).

In Glaze an attempt is a nonce paired with a challenge, and the signers prepare attempts until one passes the joint rejection test. The attempts needed grow exponentially with the width of the key, so a narrower key means fewer attempts and fewer bytes. At 17 of 25 the narrower key needs close to half the attempts of Glaze's key on the same verifier ([count](../../code/calc/variants/glaze_narrower_prices.py)). The setting matches Glaze's. Signers are unaided, all but one of them may be corrupt, and they share one long-term key.

This design has a different goal from the other designs. The stock ML-DSA-87 verifier checks the signatures and the key resembles a category 5 key, but its security is at ML-DSA-65's level, by estimate.

## Key widths and security margin

When more parties hold the key than sign ($`N \gt T`$), the corrupt parties see estimates in the proof. Each estimate is a noisy sum of the pieces held by a group of parties, a piece being a short part of the key that several parties hold. Conditioned on the estimates, each coefficient of the key remains hidden, but only as an integer drawn from a Gaussian around a known centre. The deviation of that Gaussian is called the width. The key has two parts, each with a width. For Glaze's key on ML-DSA-87's verifier the widths are $`(1.0, 0.663)`$, and for the narrower key they are $`(0.7, 0.45)`$.

The lattice estimator rates Glaze's key on ML-DSA-87's verifier as far harder to break than ML-DSA-65's level requires. Another component (the proofs of scores that each signer attaches to its input to the joint test) pins the overall security of the scheme close to that level. Most of the key's surplus hardness is therefore idle margin. The narrower key gives up part of this margin and, by estimate, remains above ML-DSA-65's level.

The narrower key must remain hard, and the proof must not lose what the narrowing gains. The two sections that follow take up these two conditions in order.

## Hardness of the narrower key

Many coefficients of a narrow key are zero. In the second part of the narrower key, a coefficient whose centre is zero is itself zero 85% of the time.

Sparse keys are vulnerable to hybrid attacks, which guess some coefficients and run lattice reduction on the rest. For each candidate key we estimated attack costs with the lattice estimator, hybrid attacks included, and repeated the estimates with secret and error swapped ([the table](../../proofs/glaze-narrower-key.md#4-how-narrow), [its program](../../code/calc/margins/narrow_keys.py)).

Between Glaze's widths and $`(0.7, 0.45)`$ the gate cost of the cheapest attack drops by about 21 bits, and at narrower widths it barely changes. The limit is set by a second hybrid attack, which makes its guesses with a meet-in-the-middle search. This attack always costs more than the cheapest attack, but its cost decreases quickly. At widths $`(0.6, 0.42)`$ its gate cost is [within five bits](../../proofs/glaze-narrower-key.md#4-how-narrow) of the cheapest attack's. We stop at a second width of 0.45, at which the costs of the two attacks differ clearly, and give up the few kilobytes a narrower key would save.

## A reduction step that loses more for narrow keys, and the levelled map

The proof has to convert an instance of its assumption into the estimates observed by the corrupt parties. A procedure referred to below as the map does this conversion. In its basic form, the map makes the proof lose a factor equal to the largest ratio, over all outcomes, between an outcome's true probability and its probability under the map.

The assumption is MLWE on a grid. It samples each error from a finely discretized Gaussian and publishes the error's fractional part. As a result, the error's integer part is distributed around a known centre, as is a coefficient of the key once the estimates are known, and the map matches these two up.

A small bias creeps in here. Consider a coefficient at width $`\sigma = 0.45`$. Around a centre $`c`$, each integer $`k`$ receives the weight $`\exp(-(k-c)^2/2\sigma^2)`$, and $`\rho(c)`$ denotes the total of these weights.

- At $`c = 0`$, the integer 0 gets weight 1 and its two neighbours 0.085 apiece, giving $`\rho(0) = 1.169`$.
- For $`c = 1/2`$, the two nearest integers have weight 0.539 each, and $`\rho(1/2) = 1.087`$.

The first of these sums exceeds the second by 8%. Since $`\rho(c)`$ appears as a factor in the probability of a centre, centres close to an integer come up slightly more often. The same is true of the centres of true estimates and of the instance's fractional parts.

[The map that Glaze takes from Rime](../../proofs/rime-variants.md#5-estimates-of-the-share) samples true estimates and retains those whose centre matches the instance's fractional part. Because both are biased, the bias appears twice. How much this loses depends on the width ([Table 1 of the proof](../../proofs/glaze-narrower-key.md#2-the-levelled-map), in nats, at 13 of 19 and 17 of 25):

- Glaze's key on ML-DSA-65's verifier has a second width of roughly 1.47, at which the bias is negligible.
- At 0.663 the loss is two bits across all coefficients.
- At 0.45 the loss exceeds 200 bits.

Ratios this large occur only deep in the tail. When the loss is averaged via Rényi divergence instead of taken at the worst outcome, the step loses [0.02 bit at 0.663](../../proofs/glaze.md#larger-rows) and [half a bit at 0.45](../../proofs/glaze-joined.md#a-narrower-key).

To correct this, the extra bias is divided out. The levelled map multiplies the probability of accepting a draw by one further factor, $`1/\rho(c)`$ for a draw with centre $`c`$. With this, the bias appears once, and at 17 of 25 the largest ratio remains below $`1 + 2^{-60}`$ ([the lemma](../../proofs/glaze-narrower-key.md#2-the-levelled-map)). Nothing changes except the reduction. The reduction arrives at an instance [0.2% narrower](../../proofs/glaze-narrower-key.md#2-the-levelled-map) in its second width than the one the Rényi form produces, and the proof as a whole loses [less than half a bit](../../proofs/glaze-narrower-key.md#2-the-levelled-map), compared with [slightly less than one bit](../../proofs/glaze-joined.md#a-narrower-key) for the joined form's reduction.

This technique is known from sampling, where an acceptance step already cancels a normalization constant that depends on the centre. The levelled map is also not specific to the narrower key. It replaces the Rényi form on the wider key as well, for [Rime with share estimates](../test-split/rime-shorter.md#share-estimates) and for Glaze at 13 of 19 and 17 of 25.

## Comparison

Relative to Glaze's wider key on the same verifier, the narrower key requires fewer attempts and fewer bytes, but its margin above ML-DSA-65's level is smaller and its key is sparser. Its signature distribution relies on MLWE on a grid at deviations $`(0.699, 0.449)`$, a lattice assumption with non-standard parameters (rung 3 in [our classification of assumptions](../ground/assumptions.md)), together with ML-DSA-87's SelfTargetMSIS. At 17 of 17 the errors are [centred integers](../../proofs/glaze-narrower-key.md#2-the-levelled-map) instead. For computing the signature it uses Glaze's mechanism, on rung 4a.

The other main designs for many unaided signers meet a different goal. They produce a signature for the ML-DSA-65 verifier itself, whereas this design produces one for ML-DSA-87's verifier under a key at ML-DSA-65's level. Allowing for this difference, the narrower key sits between two alternatives. [Unaided Moulin](moulin-unaided.md) bases its signature distribution on the standards themselves (rung 1) and needs more bytes as a result. [Graupel](graupel.md) sends much less on ML-DSA-65's verifier, but depends on assumptions on rung 4b, for which no reduction is known, and requires a large table.

Key handling follows Glaze. Every signer set requires a separate pool of precomputed material specific to that set, which is lost on a restart. For this reason the narrower key approaches [a few kilobytes and milliseconds under one key](../across/open.md#cheap-signing-with-a-dishonest-majority) only for signer sets that remain together. On [a lasting engine key](glaze-lasting-pool.md) a new set prepares its test when the message comes, after a setup among all parties. Glaze's key check verifies that the public bound $`B`$ on the key vector's length is sufficient for every signer's rest. Because a failed check under a key already in use would leak information about the key, the check is performed beforehand for every set that may sign, or once for all sets when the key is generated. For $`N \gt T`$ a dealt key serves only the signer sets listed before the deal, and a party [refuses a pool for any other set](../../proofs/glaze.md#the-key-check-over-all-sets).

## Limits

- The instance differs greatly from that of any standard. Its errors, whose fractional parts are public, have a deviation below one half. MLWE with integer errors has no known reduction to it. The hardness quoted for it is the estimator's number, which includes no quantum speed-up of guessing and ignores the public fractional parts.
- Key generation depletes the margin. [Key generation](../../specs/glaze-keygen.md) has five rounds and applies to four of the parameter sets for $`N \gt T`$, under a proof for one description of the key generation ([several](../../proofs/glaze-lasting-second.md#4-proof-of-theorem-1) at larger terms); the key is dealt at 17 of 17. Each doubling of the runs costs up to a bit. By gate-count estimates the bound falls under ML-DSA-65's level [at 128 runs](../../proofs/glaze-joined.md#a-narrower-key), through its terms for proofs, and beyond $`2^{17}`$ runs the key itself has no margin left, although the specification allows $`2^{20}`$.<sup>[computed](../../code/calc/terms/glaze_narrower.py)</sup> More than $`N - T`$ corrupt parties can veto a key produced by these five rounds. Starting at $`T = 13`$, [one party can widen it](../../proofs/glaze-keygen.md#6-rules-and-limits), with the effect that honest sets rarely if ever sign, but sets containing corrupt parties go on signing.
- A wrong width can slip past all the checks. The length test applied to a rest rejects a part only if its squared length is less than half its nominal mean. A session [does not notice](../../proofs/glaze-narrower-key.md#6-rules-and-limits) a key that was dealt narrower than its parameter set requires.
- Glaze's limits are inherited. The attempt count is exponential in the threshold, and cheaters go unidentified. [A single error by the dealer](glaze-joined.md#limits) can reveal the key, and a copied process forfeits its share. Corruption is assumed static, and the proof is classical.

## Related work

[Rime in the ML-DSA-87 format](../test-split/rime-shorter.md#the-ml-dsa-87-verifier) uses ML-DSA-87's verifier for a key at ML-DSA-65's level, and so identifies the margin available on this verifier. [Pingo](pingo-87.md) uses a key on this verifier under an honest majority. The parameter sets for $`N \gt T`$ are those of [the joined form](../../proofs/glaze-joined.md#a-narrower-key), and [the proof file](../../proofs/glaze-narrower-key.md#7-sources) names the samplers whose acceptance step the levelled map follows.
