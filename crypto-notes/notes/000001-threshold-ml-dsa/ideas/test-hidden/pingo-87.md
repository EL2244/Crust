# Pingo under ML-DSA-87's verifier

We sketch here a variant of [Pingo](pingo.md) for readers already familiar with it. In the variant, a group aiming no higher than ML-DSA-65's security level signs for an unmodified ML-DSA-87 verifier. Drawing on ML-DSA-87's larger security margin, the variant obtains a reduction to the lattice problems of the standard itself. Lean checks the new step and the final games of Pingo's proof (Games 7 to 9) at these constants, in an ideal game on attempts with one dealt key, exact draws, static corruption and classical queries.<sup>[Lean](../../lean/Ml87/Pingo/Statement/Ramp.lean "onLift, onRamp")</sup> The lifted bound [has content](../../lean/Ml87/Pingo/Rate/Main.lean#L18 "Ml87.Pingo.Rate.Main.inBits") on the nine parameter sets of the three lifted keys below, it appeals to SelfTargetMSIS in the form that calls the hash twice, and it keeps a factor $`R`$ for a key check that a dealt key passes with chance $`1/R`$, a factor that [Lean bounds](../../lean/Ml87/Pingo/Rate/Main.lean#L12 "Ml87.Pingo.Rate.Main.rampRate") by 1.4 on these nine sets. For the earlier games and for key generation, the transfer from Pingo is a sketch. The comparison below explains why the variant is presented as an idea and not as a competitive design.

## Background

In Pingo, any 17 of 25 parties can sign under a key shared with a ramp scheme. Each party holds many narrow pieces of the secret, drawn on a fine grid of fractions. Whichever eight parties are corrupt, many of these pieces are always missing from their hands. The missing pieces sum to a discrete Gaussian with widths chosen by the design. Since this is not the standard's distribution, Pingo's proof reduces to MLWE at other distributions. That places it on [rung 3](../ground/assumptions.md#the-rungs). Rung 2 holds the lattice problems that the proof of ML-DSA itself uses.

A proof on rung 2 would need pieces distributed as FIPS 204 distributes a key. Such pieces are wide, and each coalition of corrupt parties has to be missing at least one complete piece. For this reason Pingo's parameter sets for a key usable by any $`2f + 1`$ of $`3f + 1`$ parties stop at 9 of 13. There is [a proved parameter set on stock pieces](../../proofs/glaze-helpers-whole.md#4-the-theorems) for six corrupt parties, but it requires all 13 holders to take part in signing.

## Using ML-DSA-87's margin

The lattice estimator, counting gates, rates ML-DSA-87's problem roughly 63 bits harder than ML-DSA-65's (see [margins](../across/margins.md)).

If a group is content with ML-DSA-65's level, it can sign for ML-DSA-87's verifier and spend this margin on one extra proof step, which shows that a ramp key is a standard key plus independent noise. The protocol stays as it is, while the argument for the same key has two endings:

- one on rung 3, with no loss for the extra step, using the widths the key actually has;
- one that reduces to ML-DSA-87's own lattice problems and gives up bits for the extra step.

For this verifier, ML-DSA-87's lattice problems fill the role of rung 2. [The ladder](../../security/ladder.md), calibrated to ML-DSA-65, lists them as rung 2\*. The margin makes a reduction on this rung possible.

## A standard coefficient inside a wide Gaussian

Each coefficient of an ML-DSA-87 key is uniform on $`-2, \dots, 2`$, a set holding exactly one representative of every residue class modulo 5. If any independent integer is added, the sum stays uniform modulo 5.

There is an approximate converse. A discrete Gaussian falls short of exact uniformity modulo 5. After its five classes are reweighted to equal weight, however, its distribution is that of a standard coefficient plus independent noise. The name used for this step is [the lift](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance).

Bits are lost in the reweighting. Denote the Gaussian's standard deviation by $`a`$. Each class's weight is within a relative error of roughly $`2\varkappa`$ of 1/5, with $`\varkappa = e^{-2\pi^2a^2/25}`$. The figure is 8% at $`a = 2.03`$ and 1.2% at $`a = 2.55`$. The true key is swapped for the reweighted one by a [Rényi divergence step](../ground/proof-recipe.md#step-1-simulating-signing-from-the-public-key). Summed over the 2,048 coefficients of $`\mathbf{s}_2`$, the narrower part of the key, these small deviations make up the loss. A wider Gaussian gives a smaller loss.

ML-DSA-87 helps both through its margin, which absorbs the loss, and through its coefficients, which take five values rather than the nine of ML-DSA-65, so that a narrower Gaussian is already close to uniform modulo 5.

## The hidden sum of a ramp key

Pingo's proof gives the corrupt parties noisy estimates of the pieces they lack, and key generation publishes the fractional part of the sum of the pieces. Conditioned on both, the integer part of the hidden sum follows a discrete Gaussian whose centre the reduction can compute.

Knowing that centre, the reduction reweights the classes and samples the noise itself. It starts from an ML-DSA-87 MLWE sample, whose secret takes the place of the standard coefficients, and adds to it the noise, multiplied by the public matrix as the key would be. The argument is Pingo's, with different constants and with this lemma as the one addition.<sup>[Lean](../../lean/Ml87/Pingo/Statement/Lift.lean "lifts"), and [on a ramp](../../lean/Ml87/Pingo/Statement/Ramp.lean "lifted")</sup>

## Choice of widths

How wide to make the key is a trade-off. By a signer's key term we mean the term that its piece of the key contributes to its response. The narrower the key, the shorter the key terms, the more often the joint rejection test passes, and the fewer attempts a signature takes. In the lift, on the other hand, a narrower key loses more bits.

The deviations on $`\mathbf{s}_1`$ are 2.7, 3.0 and 3.6, in step with $`a = 2.03`$, 2.55 and 3.1 on $`\mathbf{s}_2`$. At advantages summing to $`2^{-249}`$, the estimate for one call of the hash, the lift loses about 61.3, 10 and 0.9 bits.<sup>[Lean](../../lean/Ml87/Pingo/Statement/LiftSize.lean "liftKeys")</sup> These losses fall as the advantage grows. Games 7 to 9 add 0.43 bit and $`\log_2 R`$, along with a term for collisions and terms under $`2^{-94.8}`$, at $`2^{72}`$ attempts and $`2^{64}`$ releases. The work of the reduction enters none of these figures.<sup>[Lean](../../lean/Ml87/Pingo/Statement/Stock.lean "inNumbers")</sup> Relative to the estimated margin, two widths stand out:

- For $`a = 2.03`$, the lift uses up nearly all of the margin of 63 bits, and the key ends at about the level of ML-DSA-65.
- For $`a = 2.55`$, a term that is in the proof regardless is large enough to absorb the loss. The parties exchange ML-KEM-1024 ciphertexts during key generation, and that term already sets the level, somewhat short of what a standard ML-DSA-87 key reaches.

ML-DSA-87's format is not free either: commitments go from six ring elements to eight, a third more, and responses from five to seven, two fifths more. No part of the relation a signer proves varies with the dimensions, so the relation is no larger. In exchange, every kind of key can be narrower. Pads, masks and locks must be sized for this format. Left at Pingo's lengths, they let part of an honest image, cell or response show through ([rows, constants and tests](../../proofs/pingo-87.md#2-rows-and-constants-on-ml-dsa-87)).

The ending on rung 3, carried out at the key's real widths, puts no constraint on those widths. A rebalanced key has standard deviation 3.5 on $`\mathbf{s}_1`$, which the response hides behind a wide nonce, and 0.9 on $`\mathbf{s}_2`$ ([rows](../../code/calc/variants/nearer_costs.py)). The narrow key has 1.0 and 0.663. This is the narrow key from [Glaze on ML-DSA-87's verifier](glaze-87.md#two-keys).

## Teams of standard pieces

Pieces with the standard distribution benefit too, and their argument ends on the standard's lattice problems, as before. On ML-DSA-87 such a piece has variance 2; on ML-DSA-65 it has 6.7. The joint test accepts if the sum of the signers' scores and a secret, exponentially distributed draw reaches a level $`\Lambda`$ ([as in Glaze](glaze.md#the-joint-rejection-test)), and about $`e^\Lambda`$ attempts go by before a pass. Smaller pieces bring $`\Lambda`$ down, and the number of attempts comes down with it.

A partition into teams puts this to use. The 25 parties form nine teams, a team holds one standard piece, and in each team one member draws a nonce. Nine teams are more than eight corrupt parties can occupy, and so one piece escapes their control.<sup>[Lean](../../lean/Ml87/Pingo/Statement/Lists.lean "teams"), and [the game on teams](../../lean/Ml87/Pingo/Statement/Stock.lean "onTeams")</sup> By a sketch, Pingo's key generation [carries over to teams](../../proofs/pingo-87.md#1-keys), provided each party tests the list in the description: nine disjoint teams that cover all 25 parties, each with one to nine members. Without this test a description can put a corrupt holder on each piece or leave a piece public, and eight parties hold the key. In signing, each signer tests that the active signers named for a pool are nine distinct members of the signing set, one in each team.

Teams have downsides. They are of use only to signing sets of 17 that contain someone from every team. Besides, 17 signers cannot be spread two to a team over nine teams, so every signing set has a signer with no teammate present, and that signer works in every block.

## Comparison with other designs

[Frazil](frazil.md) signs for ML-DSA-65's verifier, and the security of its mechanism comes from the standards themselves (rung 1). It has fewer rounds and a smaller total of bytes sent and received than the key at $`a = 2.03`$, both when all 25 parties preprocess and when only 17 are online.<sup>estimated: [Frazil](../../proofs/frazil.md#6-rows-and-costs), [this design](../../code/calc/variants/nearer_costs.py)</sup> Its form for 17 online parties is limited to the 17 signers named at key generation, but this design lets any 17 of 25 sign. [Robust Frazil](frazil-robust.md) tolerates any eight offline too. [Serac](serac.md) is another design at rung 1 that sends less, provided all 25 are online. A group that needs ML-DSA-87's actual security level is better off with [Frazil on a standard ML-DSA-87 key](../across/other-sets.md).

The idea pairs narrow pieces of a ramp key with a reduction to the same problems as the standard. It has no analogue on ML-DSA-65, which lacks a margin and whose coefficients have nine possible values. ML-DSA-44 has the same five coefficient values, but like ML-DSA-65 it has no margin.

## Limitations

- The state a party stores is made of seeds on disk and pools in memory. If more parties are corrupt than the threshold allows, their stored state opens the masks, and a signer's key term can be seen after enough responses have been released. When teams are used, the key follows immediately from the stored state of nine parties, one from each team, and on nine teams of two (17 of 18) from that of any nine. On a ramp at 17 of 25, the stored state of any 14 parties gives the narrow or the rebalanced key, one fewer than in Pingo.<sup>[measured](../../code/calc/variants/ramp_stores.py) on normal draws</sup> The stored state of 13 parties should give the narrow key in at most about $`2^{44}`$ steps.<sup>[estimated](../../proofs/pingo-87.md#1-keys)</sup>
- The key is formatted as a NIST category 5 key without reaching that category's security level. ML-KEM-1024's term caps the level of every key, about 14 bits under a standard ML-DSA-87 key among 25 parties. Two keys end lower: on rung 2\* the key at $`a = 2.03`$ reaches ML-DSA-65's level only, and the narrow key lies about 24 bits under a standard ML-DSA-87 key.<sup>estimated: [reserves](../../security/margins.md#reserves), [keys](../../proofs/pingo-87.md#1-keys)</sup> With no margin left in the key at $`a = 2.03`$, a coordinator that restarts key generation removes one bit of security with each doubling of the number of runs.
- The argument is for static corruption, and the lift applies to classical attackers. It assumes, as a heuristic, that an attacker's success is proportional to its work. Under the quantum cost models [the margin](../../security/margins.md#reserves) is 53 or 31 bits, less than the [61 bits](../../code/calc/variants/nearer_terms.py) that the key at $`a = 2.03`$ loses, and this form is outside the scope of Pingo's quantum proof.
- Signatures are longer than ML-DSA-65's by two fifths, keys by a third.
- [Pingo's own limits](pingo.md#limits) apply here as well. Its code and its proof for one seed in several groups do not cover this format.
- The group key is in the same format as an individual signer's key. It must not be enrolled either as an identity key or as a key for claims. Signers reject any context with the prefix "pingo/". That prefix misses the context of claims, "pingo-robust/claim", so there the duty not to enrol has no backstop.

## Related work

[Nilas](../test-skipped/nilas.md) and [Flurry](../test-skipped/flurry.md) drop the rejection test and apply the same lift. Their keys are wide enough for its cost to be negligible.

[The ramp proof](../../proofs/rime-wider.md#6-no-form-on-rung-2-at-these-widths) judges the lift too expensive for Rime's local tests, where each signer tests the piece it holds.

Pingo's seeds hold it to 17 or so signers. With [masks dealt by each prover](pingo-wider-check.md#dealt-masks), the narrow key stretches to larger groups, each party holding one Gaussian piece and not a share in a ramp scheme. Like Pingo, this construction, when run on teams, accepts only signing sets that include a party from every team. On teams of two, those sets make up $`\binom{25}{8}2^{17}/\binom{50}{33} = 1.4\%`$ of the sets of 33 drawn from 50 parties and $`\binom{50}{17}2^{33}/\binom{100}{67} = 0.03\%`$ of the sets of 67 drawn from 100. The theorem for dealt masks is stated for ML-DSA-65's verifier, for 25 holders and for an engine proved for up to 31 signers. It is an open question whether the theorem extends to this verifier and to groups of 50 or 100.

The note [More room](../walls/more-room.md) uses the same lift for a ramp key under a modified verifier.

The idea that a secret conditioned on noisy estimates is a Gaussian centred at a known point comes from [Hint-MLWE](../../references.md#klss23). The Rényi step is the one in [Bai et al.](../../references.md#blrsss18). [Mithril](https://eprint.iacr.org/2026/013) (Table 9) and [Rime](../test-split/rime-shorter.md#the-ml-dsa-87-verifier) show that, from three signers upwards, short pieces send fewer bytes on ML-DSA-87 than on ML-DSA-65.
