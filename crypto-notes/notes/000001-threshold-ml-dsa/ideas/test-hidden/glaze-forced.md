# Glaze with a forced nonce

What follows sketches a variant of [Glaze](glaze.md) in which a party does not get to choose its nonce. A party commits to a vector, a public coin then applies a uniformly random rotation to it, and the result is that party's whole nonce. The change makes Glaze's false commitments and false responses leave certificates naming their sender, and the nonces are as local as before. In FROST a bad response is already traced to its sender; in Glaze it is not. The design is a sketch, written for readers who know [Glaze](glaze.md) and [certificates](../across/certificates.md).

## Identifiable abort in Glaze

In Glaze, each party commits to a short nonce drawn from its private coins. From that nonce and its share of the key it also computes a scalar, its *score*. Whether the attempt passes comes down to one joint test on the sum of the scores. A passing attempt is *released*, and the signature combines its responses.

A false score is detected because each party proves its score on a released attempt. A false commitment or a false response escapes detection: it spoils the signature, and the culprit stays unknown.

The aim is *provable abort up to silence* ([certificates](../across/certificates.md)). For every false message that changes an outcome, one of two things is then the case:

- a *certificate*, made of the cheater's signed messages and checkable by anyone, names that cheater; or
- a named party owes a message. Silence cannot be proved false, and no other case ends in a debt instead of a conviction.

This is reachable only when every message is determined by data that its sender committed to. The nonce in Glaze is not so determined.

## Norm bounds do not check a local nonce

Look at one coordinate of the summed response. It adds up $`T`$ Gaussian parts, with each party contributing one from its private coins, and the sum must be below a bound for there to be a signature.

A judge whose input is one party's messages and the public data, and which almost never convicts an honest party, cannot reject a part lying as far out in the tail as an honest part now and then reaches. A cheater can send such a part on purpose, and do so every time. No bound on the coefficients stops its messages, yet the spike exhausts the room that the other parts need, and many released attempts then end without a signature.

A more subtle cheater draws an honest nonce conditioned on one coordinate being large. A judge looking at one release almost never names it. One that reads many opened nonces does, and [audited Glaze](glaze-audited.md), a neighbouring sketch, uses such a judge.

Applying to each nonce a public signed monomial $`\pm X^l`$, drawn after that nonce is committed, makes it hard for several cheaters to line up one spike each. It does not stop a solitary cheater: a spike is as high after the monomial as before, and a nonce is not limited to one spike.

Here the nonce itself runs into the obstacle of [private noise](../across/certificates.md): noise from private coins that a cheater can shape while looking honest. No bound can judge a nonce that its owner chooses, so the choice must not be left to the owner.

## Forcing the nonce by a public rotation

Glaze already applies this kind of forcing to one small vector, the *latent*, which the score is computed from.

1. The party commits to a *direction*, meaning a vector with only an upper bound on its length.
2. A uniformly random rotation, chosen by a joint coin, is applied to the direction.
3. The party also commits to a secret index, which the coin shifts. At release the party proves that the length lies in the thin *shell* that the shifted index names.

Whichever unit direction was committed, rotating it gives a uniformly random direction. Once its length is also in the shell, the vector is standard normal up to where in the shell it sits.

In the forced-nonce variant the entire nonce is treated this way. The latent in that case has 2,817 coordinates, namely the 2,816 of the nonce plus one extra that Glaze uses to pad the score. The coin determines the rotation as a product of random reflections, which makes it exactly orthogonal.

No matter what a cheater committed to, its nonce is close to a uniformly rotated vector whose length lies in a thin shell, or below the shell if the committed direction is short. Such a nonce is free of spikes and not aligned with the nonce of any other party. If a signature fails despite this, the failure is an event of a distribution close to the honest one.

An honest party applies the rotation in high precision to its unrounded direction, scales the outcome to the nonce's widths and rounds it at random, using a small private noise known as the *dither*.

## Proving the nonce without revealing the key

When releasing, every party proves that its nonce was produced by this procedure. The proof is limited to integers, and its inputs are a direction rounded to 18 bits and a rounded rotation matrix.

A nonce defined exactly by these rounded values would give an exact proof. Every nonce would then lie on a public lattice, however, which can expose the key. When the direction has 12 bits, adjacent lattice points are $`\sqrt{2817}/2^{12} \approx 0.013`$ deviations of the nonce apart. The shift that the nonce must hide measures around 0.1 in the same unit as in Glaze, which is about 0.002 along each coordinate. An observer who sees a response can reverse the rotation, round to the lattice and read off the party's share. At 18 bits the points are 0.0002 apart, a tenth of the shift, and unaided rounding no longer recovers the share. Yet the nonce is still a point of a public lattice, and we lack any argument that a nonce of this form hides the shift.

For this reason the proof establishes only that the nonce is within a small *slack* of the rounded product, a margin much smaller than the deviations of the nonce itself. The slack has no effect on the score and hardly any on a response.

The slack does leave one gap open. A party's commitment in Glaze is the *image* of its nonce under the public matrix $`[\mathbf{A} \mid \mathbf{I}]`$, rounded to a grid of cells, and the hints of the ML-DSA signature are read off the errors of this rounding. Because of the slack a cheater has many images to choose among, and could select one whose rounding errors are large. To close the gap, a party hashes its exact image first, and a second coin shifts its grid of cells only afterwards. An attempt has one image and meets this coin once.

Care is also needed with another input. The score depends as well on part of the party's share, called the *rest*. The rest must be fixed before the coin: with one piece per party by the deal or by a proof at key generation, and otherwise by a commitment made for each block. Each proof takes it in under a fresh mask. Committing the rest a single time for all prepared attempts would reveal it after a handful of proofs.

The proof system operates over its native field and checks an image modulo $`q`$ by taking random linear combinations of its rows, each with an integer quotient. The combinations have to be chosen after the nonce is committed, the quotients after the combinations, and the quotients have to remain hidden. Hence the witness is bound in three stages.

## Checks and their binding

The set-up publishes the image of each piece of the key, and these images must add up to the public key (plus the image of the public recentring vector, where the key has one). With no dealer, each party proves once, in key generation, that the pieces assigned to it are short in sum. Each party proves at release that its slack is small, that its nonce is in range, that its length lies in its shell, that its score is correct and, as in Glaze, that its share of the secret exponential variable fits the share of the link that it signed in the pool. The proof also ties the nonce to its image, and anyone can check the party's commitment against that image.

### One piece per party ($`N = T`$)

The key is shared as short pieces, one held by each party, and a party proves that its piece is short and consistent with a public image of it. The party's response travels in the clear. Any observer can test it against the images of the piece and of the nonce, and against a bound on each coefficient. If two short responses were given for the same images, their difference would be a short vector $`v`$ with $`[\mathbf{A} \mid \mathbf{I}]\,v = 0`$. Under MSIS the check is accordingly binding, at a norm in the neighbourhood of that of ML-DSA-65's own strong unforgeability, and a false response needs no reply from the party that sent it.

### More parties than signers ($`N \gt T`$)

Sent in the clear, a response would reveal a piece that several honest signers share, modulo their number. For this reason responses carry pairwise masks that cancel in the sum. Checked individually, a masked response binds nothing, since it cannot be tested for shortness and keeps passing after a shift by any vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$, such as $`(\mathbf{e}, -\mathbf{A}\mathbf{e})`$, which anyone can compute. A released attempt that ends without a signature is a failure, and a failure opens a *dispute*:

- each signer proves once that its response before masking is a short nonce plus the challenge times a share of honest size consistent with its image;
- it also sends one *mask sketch* for every pairwise mask, built from a few random linear combinations of the entries of that mask. If, within one view, the two sketches of a pair differ, the end that encapsulated the pair key opens its coins, and the party whose sketch disagrees with the mask is convicted.

A party answers one dispute for each release, since each answer under a new view would show further combinations of its masks.

### Pool

Like Glaze, the design prepares its attempts ahead of time in a pool, where an engine generates them from seeds. This design also has each party commit in the pool, attempt by attempt, to one direction and its shell index. On failure of the pool's checks, all parties sign that they are dropping the pool, and a party opens the seed of its engine only once it holds $`T`$ signed drops, its own among them; a replay then names any party whose messages depart from its seed. Directions, indices, radii, dithers, the secrets of coin tosses and the masks of commitments and proofs come from a second seed, which is never opened. A party that passes signs a final echo and, in the same act, erases the seed of its engine. A party never signs a drop after its final echo, nor a final echo after a drop. Nonces are generated strictly after the last final echo, with the result that an opened seed is never combined with a nonce.

### Blocks

Before any score is opened, each party hashes its scores for a block of attempts, and a coin obtained from the opened scores then selects a passing attempt. A block in which no attempt passes may have failed because of a false score. When that happens, each party proves either all of its scores in the block or, in the *audited form*, only the score selected by the coin. Both proofs cover the party's share of the secret exponential variable and its link; without this, false shares would make every block fail and pass every audit. These proofs are zero-knowledge: opening the commitments of a failed block would show differences of shares of Glaze's secret exponential variable, and with them differences of honest scores, which are linear samples of the key. Any proof on a block uses the block up, and no response follows an audit or a proof of all scores.

### Message binding

Each party puts its signature on every message, and that signature covers, besides the message, the key, signer set, session, block, attempt, step and the digests of the party's view. A message under another view is equivalent to silence. A pair of contradictory signed replies from the coordinator convicts it.

## Setting, costs and comparison

The setting is $`T`$ of $`N`$ with $`T - 1`$ static corruptions and an untrusted coordinator, which must be honest for lies to be caught and for signing to complete. The verifier is stock ML-DSA-65 with one key. The core relies on Glaze's assumptions and, with one piece per party ($`N = T`$), also on ML-DSA-65's own MSIS instance. Blame adds MSIS. With more parties than signers its norm grows with the denominators of the shares, and where these are large no reduction binds the shares in a dispute.

In Glaze a false score is caught, but a false commitment or response names nobody. A forced nonce extends public blame to these messages while keeping nonces local. Unaided Moulin tolerates the same corruption with one joint nonce and names nobody; [unaided Moulin with an exact switch](../across/moulin-unaided-exact.md) removes a party's choice of noise as this design does, with its one joint nonce.

The cost is computation and bytes. At every release each party proves the whole nonce, a rotation in 2,817 dimensions, where Glaze's own statement has 257. Each party downloads $`T - 1`$ such proofs, so its downloads, dominated by the other parties' release proofs, exceed Glaze's. Alternatives that give blame with less traffic are [proofs on demand](glaze-named.md) and [audits](glaze-audited.md). Proofs on demand also force the nonce but prove it only after a failure; their lower traffic comes partly from a cheaper pool. Neither names a silent cheater to outsiders without a board.

Some deviations are not attributed:

- a false commitment in an attempt that is never selected, and a false masked response that still gives a signature; neither has any effect;
- a false score in an attempt that is neither selected nor audited can make a block fail, and a few blocks are lost before an audit names the cheater.

Three limits matter for an implementation:

- if parties construct the rotation matrix differently, an honest party can be convicted;
- the public test of a debt is not specified, so only the coordinator knows which party owes a message;
- with more parties than signers, each pool generates fresh pairwise keys, so ML-KEM-1024 enters the bound once per pool and honest pair, and disputes add traffic after every failure.

As in Glaze, corruption is static, a pool serves one signer set and the key cannot be transferred. For $`N \gt T`$ the sketch assumes a dealt key.

## Security argument

The argument is a sketch. It adapts Glaze's and needs a new lemma on the honest nonce.

- *Soundness*, the property that no certificate names an honest party, has a short argument. A check inspects public data and the signed messages of one party, and an honest party passes it. The exceptions are range checks, which an honest party fails with negligible probability.
- *Completeness*, the guarantee that lies are caught, holds when the coordinator is honest. After the pool, any message that changes an outcome is determined by committed data and public coins, and one of the proofs or the response check tests it.
- The bound for *unforgeability* would be Glaze's, plus terms for the larger proofs, the identity keys, the replay, and an abort at a large rounding of the matrix, which is small if the rounding errors are independent. If each party holds one piece, the MSIS instance of ML-DSA-65 appears in the bound. In the other case both the mask sketches and ML-KEM-1024 appear in it, ML-KEM-1024 once per pool and honest pair.

## Open problems

Six steps are unresolved:

1. The relation over the integers, with the proof system's lemma for three stages.
2. A replay that a third party can judge and that reaches further than the final check built into the engine.
3. A binding of the shares in a dispute where their denominators are large.
4. Blame in key generation, a parameter set for it, adaptive corruption and quantum adversaries.
5. The lemma on the rotation in 2,817 dimensions, and whether the rounding errors of the matrix are independent.
6. For $`N \gt T`$, a smoothing lemma showing that the mask sketches, read beside the masked responses, are uniform apart from their total.

[Audited Glaze](glaze-audited.md#related-work) is another sketch. It describes the mask sketches and proposes answers to steps 2, 3 and 6 in its own protocol.

## Related work

Coin tossing into the well [[Goldreich 2002](../../references.md#coin-well)] forces a committed sample by a joint coin. Certified differential privacy applies it [[Bell et al. 2024](../../references.md#bgkw24)], and verifiable samples of one party from joint randomness are found in [[Sabater et al. 2023](../../references.md#shpr23)]. The check of one party's response against a public image of its short share appears in *[Hermine](../../references.md#hermine)*, and [Unmasking TRaccoon](../../references.md#unmasking-traccoon) has proofs after a failure. [Stewart](../../references.md#stewart80) devised the construction of a Haar rotation as a product of reflections. [Unaided Moulin with an exact switch](../across/moulin-unaided-exact.md) takes away a party's choice of noise by the same means, with the local nonces swapped for one joint nonce.
