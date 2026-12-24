# Shift-after-sign in Lean

These files prove the core of [the lattice signature that the host shifts after signing](../../../notes/keys/shift-after-sign-signature.md): its algebra, its rejection sampling, and the unlinkability of one action with one signature in a finite model.

## Algebra

`ShiftAfterSign.lean` is stated over an arbitrary commutative ring, with its names in the namespace `ListRejectionSig.Shift.Params`.

- `shift_eq_view`: the published signature is the function `view` of the shifted key, the challenge and the shifted response, and of no secret.
- `forgery`: an accepted signature gives a short solution under the original key, for any randomizer whose product with the challenge has bounded norm. `forgery_selfTarget` puts its hash equation in the form of SelfTargetMSIS, when the challenge hash reads its input through rep.
- `fork`: the algebra of the forking argument.
- `second_sig`: a second signature with the same key, message and challenge gives a short kernel vector or a collision of the challenge hash.

`Roots.lean` and `Concrete.lean` fill in the page's rings, rounding, grid, Euclidean norm and randomizer test, for every even degree and every modulus. Byte encodings are not covered. These two files use the namespace `ListRejectionSig.Shift.Concrete`.

- `spec_le`, `shifted_verifies` and `shift_back` correspond to parts (a), (c) and (d) of Lemma 1, and `shift_eq_view` supplies the first half of (c). `ok_short` shows that a randomizer passing the test has bounded length, and `rep_injective` is the rounding fact on which Theorem 2 relies.
- `shift_back_setII` is part (d) for set II, and `setII_witness` shows that its hypotheses are jointly satisfiable.
- `any_key_without_test`: if the test is removed, any key can be moved onto any other by some randomizer.

## Probability

The results in this section are stated for a finite model. Short vectors there lie in a finite module, distributions are finite weights, and the challenge hash is a uniform function on a finite domain. The bounds are expressed with collision probabilities and the rejection error $\delta$. Files in [the list-rejection folder](../list-rejection-signature/) import these and use the same namespace, `ListRejectionSig.ListSignerMasking`.

- For rejection sampling there are `pacc_eq` for the acceptance rate, `loop_law` for the geometric sum that gives the output of the uncapped loop and `tv_accepted` for how far an accepted sample is from its target. `accepted_le`, `trial_facts` and `value_le` prove the multiplicative bound, both for one trial and for many adaptive ones.
- Masking the key is the subject of `unlink_bound'` and `mom2_two`. The first uses second moments to bound the shifted key's distance from the uniform distribution on the grid, on average over the matrix and a uniform public offset on which the key does not depend. The second works over a product of two fields and bounds a second moment by collision probabilities.
- `unlink_public_offset` is the unlinkability result. It bounds the advantage of an unbounded distinguisher that has the full table of the challenge hash. Two fixed signers are compared, and either one may be the keyless signer of an output (`Setup.output_delta`). Randomness is true, trials are not capped and the tag is not modeled. The ring is a product of two fields, the matrix and the offset are uniform and public, the bound is on the mean over both, and the table may be read before the message is chosen. Tests are valued in $[-1/2,1/2]$, and when both loops can stop this is the same as valuing them in $[0,1]$ (`realA_shift`). A run that cannot stop counts as 0. `published_eq` makes the bound apply to the signature that Shift publishes.
- The steps toward it are in `RandomOracleHop.lean` (the acceptance rate under a fixed table), `OneSpendComposed.lean` (from one accepted trial to a law with no key), `AdaptiveMessages.lean` (a message that depends on the table), and `LeftoverHashLemmas.lean` with `LinearMapMoments.lean` (the second moments).
- `Witness.lean` works through an instance with uniform nonces over a field of $Q$ elements. With a uniform randomizer it meets the hypotheses, and the bound is $2\sqrt{3/Q}+3/Q$, though the two outputs are in fact identical (`Small.hides`). With no randomizer the advantage is 1 whenever the two public keys differ (`Small.links`). A toy scheme on the same ring meets the hypotheses of `published_eq` (`Small.par_published`).

The Gaussian estimates that evaluate these bounds at the page's parameters, two signatures under one shifted key, adaptive choice of keys and the forgery games are proved only on the page.
