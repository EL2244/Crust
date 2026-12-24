# Unaided Moulin with certificates

Here unaided Moulin is extended so that any deviation that makes a signing attempt fail leaves behind a certificate that any third party can check, except when the deviating party stops responding. It takes [naming cheaters in unaided Moulin](moulin-unaided-identify.md) as its starting point.

In unaided Moulin, $`T`$ of $`N`$ parties can produce one signature that the ML-DSA-65 verifier of FIPS 204 accepts without any change to that verifier, while up to $`T - 1`$ of them are corrupted. The nonce is secret-shared modulo a large prime $`P`$. Each party performs a local modulus switch: it rescales its share to ML-DSA's modulus $`q`$ and adds the dither, Gaussian noise that it samples.

After a failed attempt, the identifiable-abort layer from the page on naming cheaters points to the party that deviated. The layer leaves two gaps. First, each party commits to four sets of dithers and three of them are opened, which lets a false set escape with probability one in four. Second, its verdicts persuade the coordinator but no one else.

Both gaps are closed here by two techniques from [Glaze](glaze.md):

- a coin drawn after each party commits forces its dither to follow the prescribed distribution, and audits by opening become unnecessary;
- only after a failure is a short hash-based zero-knowledge proof used to bind a party's messages to its commitments.

If every message is signed, a proof that fails is a certificate: a byte string from which a judge (any third party that reads the key's public record) identifies one party or none. The design is a sketch, for static corruption in the classical setting. It models the draws as exact real numbers, whereas the theorem proved for unaided Moulin holds for the integer samplers used in implementations.

## Forcing the dither

A proof that a dither is short would be insufficient: cheaters can choose dithers of honest norm that all point the same way. The design instead takes that choice away from the party.

A normal vector is the product of a uniformly random direction and an independent radius, and the design forces both. The nonce's eleven polynomials are each read as a vector of coefficients, and for each of them a party commits to a direction and to a string of bits. The coin then provides:

- one random rotation of the committed direction of each polynomial. A uniform rotation turns any direction of the right length into a uniform direction, regardless of what was committed;
- random flips of the bits. After flipping, the bits are uniform and pick one of many shells, narrow intervals of radius whose probabilities are known. The radius must fall in its shell, up to a small tolerance.

The party's forced dither is the one that its commitment and the coin fix in this way. An honest party is unaffected: its direction and bits are uniform and hidden, and it samples the radius within the shell from the correct distribution, so for any value of the coin its dither, before rounding to integers and the addition of a small draw, is exactly normal.

A cheater's freedom shrinks to a slack. The proof operates on integers: the committed direction and the rotations are rounded to a fixed precision, whereas an honest party rotates its direction at finer precision. The proof must allow for this discrepancy and for the width of a shell, and a cheater can take advantage of that allowance. The slack must be small in comparison with the nonce summed over all signers, and a formula [further down](#residual-influence-of-cheaters) bounds its effect.

## An exact form of the modulus switch

The proof is made of equations modulo $`P`$. The modulus switch, however, divides by $`P`$ and rounds. In the layer, the switch is made linear by publishing the residue of this rounding. Here no residue is needed, since $`P`$ is chosen to have the form $`P = mq + 1`$ for some integer $`m`$.

We work with one coefficient. Write $`X \in [0, P)`$ for a party's old share, taken after [the public factor](nonce-from-signs.md#modulus-switching-on-additive-shares) that the switch applies first, and $`e`$ for its dither, measured in units of the new share. The new share is $`Y = qX/P + e + \varepsilon`$, in which $`\varepsilon`$ denotes the rounding error. Multiplying by $`m`$ and substituting $`mq = P - 1`$ gives

```math
mY - X = me + m\varepsilon - X/P ,
```

which makes $`mY - X`$ equal to $`m`$ times the dither, up to the rounding and a term less than one. The new share is significant only modulo $`q`$, and replacing $`Y`$ by $`Y - q`$ moves $`mY - X`$ by $`-mq \equiv 1 \pmod P`$. Because $`m = 240 \cdot 2^{13}`$ for [Moulin's prime](nonce-from-signs.md#modulus-switching-on-additive-shares), a step of one is negligible, and the slack absorbs the rounding. For each coefficient, then, one equation modulo $`P`$ compares the new share with the forced dither.

The equation means this only if its terms are integers much smaller than $`P`$. Modulo $`P`$ nothing sets a fraction apart from other residues: one half is $`(P + 1)/2`$, and a half among the small terms would shift $`Y`$ by $`q/2`$. Glaze's [test by random projections](glaze-lean.md#a-masked-random-projection-in-place-of-the-digits) keeps fractions out. Every row of the test makes public a random combination of the values under a short mask, and all rows must be short. A half gets through any one row with probability one half, which caps the soundness of a row at one bit, so the test needs at least one row for each bit of soundness.

After this comes a second rounding. Every party's share of the nonce contributes a part of $`\mathbf{w}`$, the signature's commitment, and the party rounds its part to 14 bits. Left unchecked, cheaters could trade shares until all their parts rounded alike. The defence is that each party first hashes its exact part, and a coin drawn afterwards shifts the grid on which it rounds. The hash also binds the party's nonce share. Two shares that the proof accepts and that map to the same part of $`\mathbf{w}`$ differ by a vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$. The binding needs shares accepted by the proof to lie so close together that, except for a negligible fraction of matrices $`\mathbf{A}`$, that kernel holds no nonzero vector that short.

## Proofs after a failed attempt

An attempt pairs one nonce with one challenge. In unaided Moulin, the MPC that evaluates the rejection test closes with a final check. Failures before that check are replayed from seeds, the same way as in the layer. Because all rounds are signed, a judge can repeat the replay [as in audited Glaze](glaze-audited.md).

After the check, an attempt that gets to its final round but produces no signature falls under one of three cases:

- Rejection. The MPC computes a check value that is zero only when the opened values were correct and the test rejected. Links between parties may be public, and a cheater speaking last could then see the honest shares of this value and cancel them. Each party's commitment to its share therefore comes one round earlier.
- Near miss. The response meets the bound on $`\mathbf{z}`$ and falls short only in its hints, the few values from which the verifier recovers the high bits of $`\mathbf{w}`$. Every signer publishes its part of $`\mathbf{w}`$ and proves its dither, its modulus switch and the first message it sent in the attempt.
- Any other failure. Unless the correct response was too long, which grows more likely as signers are added, some party deviated. Every signer gives a proof for each of its messages.

The coordinator asks for proofs in the second and third cases, and also when the first round of an attempt yields no usable challenge or the check on loading the key fails. No proof of the later messages is needed for a near miss. Here is why. The proofs handed in confirm that $`\mathbf{w}`$ was opened correctly. When the opened scalar $`v`$ was false or the test rejected, the conditional-release mask, which is derived from MACs and equals zero only on a genuine pass, was never lifted, and the response stayed hidden from everyone. A near-miss response that the cheaters put forward would in that case be a forgery in all but its hints. Otherwise the near-miss response can be compared with the correct one. If the correct response is not a near miss, the attempt would have failed in any event. If both are near misses, the two differ by a solution to MSIS unless they are equal, and in that case the correct response itself produced no signature.

The values are held under two kinds of commitment. An attempt's values go into hash-based commitments, none of which is opened more than once. No value but the stored key share is used across many calls. It is kept under a statistically hiding lattice commitment, and during key generation each party receiving a share gives one proof that the commitment contains it. These take over from the layer's commitments, so the design does without the ring-LWE instance that hid the latter.

## Residual influence of cheaters

When all proofs pass, the dither of each cheater is the sum of its forced dither and its slack, and the shifted grid makes all roundings of $`\mathbf{w}`$ uniform. The hash of the cheater's part of $`\mathbf{w}`$ set that slack at a time when the hidden nonce was not yet known, so the slack does not depend on that nonce. The nonce, moreover, is approximately normal. The influence of cheaters is accordingly limited to a small shift of a normal vector.

After a shift by $`d`$ standard deviations, any event that had probability $`p`$ has probability at most $`\Phi(\Phi^{-1}(p) + d)`$, with $`\Phi`$ denoting the normal distribution function. We apply this to the event in which an attempt that the test accepts ends without a signature and without anyone being named. Since any such loss must be made good with additional attempts, the formula gives an upper bound on the extra bytes that cheaters can cause while staying unnamed, and it needs no model of the attack.

The bound sums the shifts as though they all pointed in one direction. For large sets it is loose as a result.

## Cost

Relative to unaided Moulin with plain aborts, the design adds the commitments and a signature on each message. Proofs are sent once in key generation and otherwise only after a failed attempt.

## Scope and limits

Smaller sets have alternatives. [Glaze with proofs on demand](glaze-named.md) names cheaters by proofs after a failure for the same verifier, but for its signature distribution it relies on MLWE with other distributions or sizes. At threshold 3 of 5, [helped Gyre with certificates](../across/certificates.md) does not need an answer from the cheater after preprocessing has finished. This design is meant for larger sets on the verifier of ML-DSA-65, or for settings where the signature distribution must depend on nothing beyond the standards and ML-DSA-65's own lattice problems.

- Naming a cheater needs an honest coordinator and one honest signer, on authentic and timely links, which need not be private.
- When a party stops answering, no certificate results. The cheater's answer is needed for a certificate, as it is for [all proofs that come after a failure](../across/certificates.md). For $`N \lt 2T - 1`$, only an outside bulletin board with a clock could record an answer that is owed but never given, and how such a board would work with this protocol is not known.
- A cloned process leaks the key. A hash-based commitment used in two proofs reveals its values. For this reason a signer's process must not be cloned once it has committed to the values of a batch of attempts.
- Implementations must be bit-identical. If two programs round a rotation differently, an honest proof fails, and the judge then names an honest party. A fault leads to the same outcome.
- The batch ends at an event. It is closed by a certificate or by an outstanding answer, and signing proceeds only while $`T`$ honest parties hold the key. A party that restarts loses its sessions, so it owes its next message. As in the layer, refusals do not name anyone.
- Key resharing is not possible. Resharing involves local noise of its own, and this design does not force that noise.

## Related designs

The page on naming cheaters refers to this rotation as a means of closing the layer's one-in-four gap. [Glaze with proofs on demand](glaze-named.md), [forced draws](../test-split/rime-forced.md) on local tests and [Glaze on samples with names](glaze-lasting-forced.md) all force an entire nonce in this manner.

Dithers are handled differently in three other designs. [The exact switch](../across/moulin-unaided-exact.md) draws its dithers from seeds under a coin drawn later, so its proof after a failure must run the sampler. The rotation and the shells take the sampler out of the proof. [Tracked Moulin](moulin-tracked.md) audits dithers by opening 8 of 38 committed sets, and its verdicts convince the coordinator and no one else. Like this design, [Graupel's disputes](graupel-cheaters.md) commit noise in advance and prove after a failure. The proofs there establish no more than that the noise is short, while this design forces the distribution of the noise.
