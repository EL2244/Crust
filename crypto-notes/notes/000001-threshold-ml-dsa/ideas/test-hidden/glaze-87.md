# Glaze under ML-DSA-87's verifier

Here [Glaze](glaze.md) is applied to the ML-DSA-87 format. At ML-DSA-65's security level, that format can hold a much narrower key, and the exponent in Glaze's attempt count shrinks as the key gets narrower.

Under ML-DSA-65 and with exactly $`T`$ signers, Glaze's proof ends at roughly 14 of 20, or 20 of 20; the form that reaches 17 of 25 there is [Glaze on samples](glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session), at 2.2 MB in 21 rounds on a dealt key. The number of attempts it needs (one attempt pairs one nonce with one challenge) grows exponentially in $`T`$ times the ratio of the key's width to the nonce's width. The verifier puts a ceiling on the nonce's width, and hardness puts a floor under the key's. A different format eases the second of these limits. Because ML-DSA-87's key has more coordinates, a much narrower key is estimated to reach ML-DSA-65's level, and ML-DSA-87's verifier accepts nonces of roughly the same widths as ML-DSA-65's. Narrowing the key while the nonce stays put lowers the exponent.

## How the format enters the exponent

A pass requires approximately $`e^\Lambda`$ attempts, with the level $`\Lambda`$ at roughly 9.5 standard deviations of the sum of the signers' scores. Each score has standard deviation $`B`$, equal to the signer's padded shift divided by the width of that signer's nonce. Hence Glaze's exponent is approximately $`9.5\sqrt{T}B`$, as the values of $`B`$ and $`\Lambda`$ in [the proof's rows for <i>T</i> signers](../../proofs/glaze.md#larger-rows) show.

$`B`$ is set by the shift $`c\mathbf{s}`$ of a hard key. Measured in standard deviations of the whole nonce, this shift has a length $`b_0`$ given by

```math
b_0^2 = \tau\sum_j \frac{n_j\rho_j^2}{\sigma_j^2} .
```

In it, $`\tau`$ counts the nonzero coefficients of $`c`$ and $`j`$ indexes the parts of the key. The $`j`$th part has $`n_j`$ coefficients, key width $`\rho_j`$ and whole-nonce width $`\sigma_j`$. Since the exponent is proportional to $`b_0`$, any format admitting a smaller $`b_0`$ needs fewer attempts.

For hardness under ML-DSA-65, Glaze's key requires widths $`(7.2, 1.475)`$ on $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$. With $`(k, \ell) = (8, 7)`$, ML-DSA-87 makes its key an MLWE instance of 3,840 coordinates rather than 2,816, and at this dimension a considerably narrower key is equally hard. Since ML-DSA-87's verifier retains $`\gamma_1 = 2^{19}`$ and $`\gamma_2 = (q - 1)/32`$ and allows 75 hints over 2,048 coefficients, the nonces keep their widths.

## Two keys

Two Gaussian keys in the ML-DSA-87 format are considered. The widths quoted belong to the piece that $`T - 1`$ parties lack, conditioned on everything the proof reveals to the cheaters; the key as a whole is wider. The first key has widths $`(1.0, 1.0)`$, matching the width of ML-KEM's error distribution but at a size and modulus where no standard uses this width. The second, with widths $`(1.0, 0.663)`$, is the key of [Rime in the ML-DSA-87 format](../test-split/rime-shorter.md#the-ml-dsa-87-verifier), referred to below as Rime-87. Narrow secrets are vulnerable to hybrid attacks. Once the lattice estimator accounts for those attacks, both keys sit above ML-DSA-65's level and below a standard ML-DSA-87 key ([security margins](../../security/margins.md#instances)).

## Changes to the proof

The games are the same as before, with a few constants altered. For the key check to bound $`B`$, Glaze accepts a challenge only when its squared magnitudes at the roots of $`X^{256} + 1`$ remain close to their mean $`\tau`$. Because ML-DSA-65's threshold of 44.76 would let almost no challenges through at $`\tau = 60`$, the threshold is raised to 54.9, which again admits [one challenge in five](../../code/calc/variants/glaze_admissible_share.py). The precision lemma has larger dimensions. The cap that the key check places on the largest rest is [refitted to the shape of ML-DSA-87](../../proofs/glaze-variants.md#ml-dsa-87). The proof concludes with ML-DSA-87's SelfTargetMSIS problem.

One step, however, grows more costly. For $`N \gt T`$, the proof moves from MLWE on a grid to the key as it appears to the adversary. Because a width of 0.663 is below the smoothing parameter of the integers, keeping this step inexpensive on Rime-87's key requires a Rényi-divergence argument or [a levelled map](glaze-narrower-key.md#a-reduction-step-that-loses-more-for-narrow-keys-and-the-levelled-map).

## Gains and limitations

Moving Glaze from ML-DSA-65 to ML-DSA-87 makes an attempt more expensive (2,048 cells of 11 bits and responses over 1,792 coefficients), but the number of attempts needed drops by a wide margin. The theorem is proved set by set, on parameter sets from 5 of 5 to 17 of 25 with cells of 11 bits and no other cheaper part.<sup>[proof](../../proofs/glaze.md#larger-rows)</sup> The gain grows with $`T`$, so it is largest where Glaze under ML-DSA-65 is at its weakest, and it compounds with [more signers than the threshold](glaze-more-signers.md).

Against these gains stand two limitations. One is that a different verifier is required: a relying party limited to ML-DSA-65 cannot use the variant, and signatures measure 4,627 bytes and keys 2,592 bytes. The other is that category 5 is out of reach. The key is formatted as a category 5 key, but it is narrower, and the whole bound lies lower still: Glaze's proofs at 192 bits and their 48-byte digests bind before the key does, [about 5 bits above ML-DSA-65's level by estimate](../../proofs/glaze-variants.md#ml-dsa-87). The engine's term of $`2^{-65.7}`$ at $`2^{64}`$ runs stands beside this margin. At this modulus neither standard has a key as narrow, and the key's hardness has no support beyond the estimator. Glaze's general limitations apply to the variant unchanged. In the five-round key generation for $`N \gt T`$, from $`T = 13`$ on, [one party can widen the key unnoticed](../../proofs/glaze-keygen.md#6-rules-and-limits), which slows or stops signing by honest sets.

The core can be aligned more closely with a standard. When $`N = T`$, drawing the pieces as FIPS 204 draws an ML-DSA-87 key would place the core on the very problems of ML-DSA-87 (rung 2\* of [the ranking of assumptions](../ground/assumptions.md)), but would enlarge $`b_0`$. When $`N \gt T`$, the same problems underlie [a lifted key](glaze-lasting-ladder.md#the-core-on-ml-dsa-87s-problems), but only in the joined form under a proof for $`2^{44}`$ attempts per party, a short-lived form, and still at ML-DSA-65's level.

## Related work

In [Rime-87](../test-split/rime-shorter.md), Rime's local tests run with this format and key.

[Celi, del Pino, Espitau, Niot and Prest, 2026](https://eprint.iacr.org/2026/013) report in their Table 9 that a party communicates less under ML-DSA-87 than under ML-DSA-65. Their comparison is for groups of three and four parties with $`N = T`$, with each key matching the level of its parameter set. This page extends their observation to Glaze's joint test.
