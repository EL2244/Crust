# A lattice merge that verifies its own proofs: three lemmas for hiding

These files prove the algebra and counting behind Lemmas 11, 14 and 15 of [the page](../../../notes/recursion/module-sis-closed-merge.md), and Lemma 4 of [the hiding release](../../../notes/zero-knowledge/hiding-lattice-release.md). Lattice smoothing, rejection sampling and Theorem 5 are proved on paper. In the Lean names, a *coin* is a challenge and a *lane* is the vector of readings of one element column.

## Multilinear values of a Gaussian vector (Lemma 11)

`MultilinearValueGaussian.lean` takes $x$ with $2^l$ discrete Gaussian entries of width $s$, read modulo a prime $p\ge s^2$. `MultilinearGauss.mle_zero_gauss` bounds the average over $r$ of $p\Pr[\tilde{x}(r)=0]-1$, and shows that this quantity is nonnegative. If $l^2\le 3p$, it also bounds the average over two points of $p^2\Pr[\tilde{x}(r)=\tilde{x}(r')=0]-1$, which is nonnegative by `MultilinearGauss.two_point_nonneg`. Where the lemma has the largest probability of a residue, Lean has its upper bound $1/s$, and the second bound has a further term $p^2s^{-2^l}$.

`GaussianFourierWeights.lean` supplies the nonnegativity (`GaussianModPrime.gw_del`) and the bound $1/s$ (`GaussianModPrime.gw_le`). `MultilinearGauss.gauss_exists` builds the distribution.

`PastaParameters.lean` proves that the page's $p$ is prime, by Lucas's test in the kernel. At $l=11$ and $s=5.86$, `MultilinearGauss.lemma11_pasta` then bounds the two averages by $2^{-246}$ and by $606/2^{254}$, which is below $2^{-244.7}$. `MultilinearGauss.numbers` evaluates the first bound, in its sharper form with $l(l-1)$ for $2l^2$, for every $p$ between $2^{253}$ and $2^{256}$.

## The sumcheck mask (Lemma 14)

`LaneMaskInjectivity.lean` and `SentCoefficients.lean` study the map from the free readings to what the verifier sees: the mask's sum, the round messages without their linear coefficients, and the lanes' values. Take $d$ masking lanes and $l$ rounds, and let the other claims be affine in the free readings.

- `LaneMaskMaps.readings_injective` is the lemma. The map is injective outside one set of at most $(dl+l)|F|^l$ pairs of challenges $(\gamma,r)$, which depends only on the linear part of the other claims. That is a share $11(d+1)/|F|$ at $l=11$. The value $\gamma=0$ can be an exception (`LaneMaskMaps.gamma_zero_not_injective`).
- `LaneMaskMaps.onto` shows that the map, where it is injective, is a bijection onto the transcripts that pass the verifier's checks. It assumes that $\gamma\ne 0$, that the masking lanes are distinct, and that the other claims have degree at most $d$ and hold for all free readings.
- `LaneMaskMaps.mask_hides` joins the two for $d\ge 2$, distinct masking lanes and linear claims whose weights vanish on the free readings: outside the exceptions and $\gamma=0$, the map is such a bijection. The set of transcripts then depends on the other readings only through the claimed sum.

In `readings_injective` and `mask_hides` the linear part of the other claims does not depend on $\gamma$. The hiding release, which weights its mask by $g^m$ and the other claims by lower powers of the same challenge $g$, frees row $1^l$ and its neighbors. `PowerWeight.lean` treats that form, which is Lemma 4 of the release.

- `LaneMaskMaps.readings_injective_power` shows that the map is injective outside one set of at most $(mdl+l)|F|^l$ pairs $(g,r)$, which depends only on the linear part of the other claims.
- `LaneMaskMaps.three_lanes_pasta` takes 16 lanes, $d=3$, $l=11$, $m=12$ and the page's $p$. The share of exceptions is then at most $407/p$, which is below $2^{-245}$.
- `LaneMaskMaps.onto_up` and `LaneMaskMaps.mask_hides_power` are `onto` and `mask_hides` for this mask.
- `LaneMaskMaps.power_roots_not_injective` shows that the count for an independent weight does not carry over to affine claims in general. With one lane and two rounds that count gives a share $4/|F|$. But if the other claims are multiples of the mask, any $m$ values of $g$ can be exceptions for every $r$, which is more once $m>4$.

## Shifted challenges and a lossy digest (Lemma 15)

In `ShiftedCoinsLeftoverHash.lean` and `ShiftWitnesses.lean`, each challenge is a shift plus an arbitrary function of a tape and the earlier challenges. `ShiftedCoins.shift_tv_eq` shows that the challenges are exactly as far from uniform and independent of the tape as the shifts are, and `ShiftedCoins.shift_uniform` is Lemma 15(b). A function that reads its own shift can cancel it (`ShiftedCoins.reads_shift`).

`ShiftedCoins.shift_blinder_le` lets the function also read a blinded digest of the shifts, provided that digest and shifts are close to independent for each tape. `ShiftedCoins.counter_hyp` and `ShiftedCoins.counter_concl` explain why it asks this of each tape: in their two-bit example, independence holds on average over the tape, and the conclusion fails.

`ShiftedCoins.lhl` and `ShiftedCoins.lhl_markov` prove the $\chi^2$ form of the leftover hash lemma for an arbitrary universal family. For such a family mapping 8,640 bits to 32 field elements, `ShiftedCoins.lossy_digest` (in `PastaParameters.lean`) derives the numbers stated in Lemma 15(a). That our digest is such a family is argued by hand, outside Lean. `ShiftedCoins.blinded_shift` combines the two parts. Let the shifts be uniform, and let shifts, blinder and tape be independent. When the blinder's share of an additive digest has divergence at most $\delta$, the challenges lie within $\sqrt{\delta}/2$ of uniform and independent of both digest and tape.
