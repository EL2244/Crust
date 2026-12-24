# Pingo on cores

The variant of Pingo described here never opens the commitment $`\mathbf{w}`$ in full, so that $`\mathbf{s}_2`$ drops out of the joint rejection test. The design combines [Pingo with helpers ahead](pingo-helpers-ahead.md) and [local tests on cores](../test-split/local-cores.md). With it, [up to 13 signers](../../code/calc/variants/glaze_cores_costs.py), all but one of them corrupt, can sign for an unmodified verifier without further help, with key pieces drawn according to FIPS 204. The drawback is that only certain sets of signers can sign.

## Background

In an ML-DSA signature, the nonce $`\mathbf{y}`$ determines the commitment $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, and the high bits of $`\mathbf{w}`$ are hashed into the challenge $`c`$. Both of the following must stay hidden:

- $`c\mathbf{s}_1`$, inside the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$;
- $`c\mathbf{s}_2`$, inside the low bits of $`\mathbf{w} - c\mathbf{s}_2`$.

The rejection test hides both.

Pingo with helpers ahead runs this test once, jointly for the entire group. Each signer samples a nonce and sends its share of the test, called a *score*, and only later proves that this score is true. An *attempt* is one nonce used with one challenge. An attempt passes with probability roughly $`e^{-\Lambda}`$, and the level $`\Lambda`$ grows with the number of signers. That design tops out at around nine signers, and the main driver of $`\Lambda`$ is the term for $`c\mathbf{s}_2`$. The noise available to cover $`c\mathbf{s}_2`$ is narrow, since ML-DSA's hints keep it much narrower than the noise on $`c\mathbf{s}_1`$.

Here, following local tests on cores, $`\mathbf{w}`$ stays hidden and $`c\mathbf{s}_2`$ is checked in public. Because the vector $`\mathbf{s}_2`$ is held in uniform shares that no score reads, the joint test covers only $`c\mathbf{s}_1`$. This removes the expensive part of $`\Lambda`$, together with many failed attempts.

## Key distribution

Denote by $`f`$ the number of corrupt parties. The key is held by $`2f + 1`$ parties, grouped into $`f - 1`$ pairs and one triangle. A trusted dealer draws the key and all seeds and hands them out over private, authenticated links, and all of $`\mathbf{t}`$ is public.

Each pair and each side of the triangle holds one piece of the key, for a total of $`f + 2`$ pieces. Each piece is short and is drawn the way unmodified FIPS 204 draws its secret.

The signers are one member of each pair and two corners of the triangle. These $`f + 1`$ signers together hold every piece. For 5 of 9, for example, the holders form three pairs and a triangle, with six pieces. The remaining $`f`$ holders act as helpers, which prepare material before the message and send nothing after it.

With two choices of signer in each pair and three in the triangle, exactly $`3 \cdot 2^{f-1}`$ sets can sign.

When $`f`$ of the signers are corrupt, exactly one piece is missing from what the corrupt parties hold. Hence every piece must individually be hard to recover, which holds for a piece drawn according to the standard.

## Rounding the commitment in secret

Computing the challenge requires the high bits of $`\mathbf{w}`$, yet $`\mathbf{w}`$ itself must stay hidden.

Before the message, the holders prepare shared random values, called *cores*, whose top digits are additionally shared as bits. Each signer masks its term of $`\mathbf{w}`$ with a core and sends only the top bits of the masked term. Once the message is known, the high bits of $`\mathbf{w}`$ are opened, and $`c`$ is computed from them.

Next, the joint test runs on $`c\mathbf{s}_1`$ only. If it passes, the low part of $`\mathbf{w}`$ is opened block by block behind [a public window](../test-opened/wrapped-response.md), that is, a second, public test on the opened low part that covers $`c\mathbf{s}_2`$.

A rejected attempt reveals no response. In that case the honest terms of $`\mathbf{w}`$ sum to a uniform value; hence the masked terms reveal nothing about the core, while fresh random digits keep the opened high bits uniform. It follows that blocks that were not opened can be reused.

## Signing

1. *Preprocessing.* All holders set up a pool of coins, rotations and deposits as in [the secret-challenge form](pingo-helpers-ahead.md#the-secret-challenge-form) of Pingo with helpers ahead, whose first folding challenge is a secret coin. They also prepare batches of cores and attempts.
2. *High bits and scores.* After the message, the signers open the high bits of a few attempts and report their scores.
3. *Low part.* An attempt passes the joint test when its scores and the coin of this test sum to a total in Pingo's window. For an attempt that passes, the low part is opened block by block.
4. *Proofs and response.* If the low part passes the public test, MAC tags under a key from each signer authenticate all opened values. The signers next prove their scores, the check is run on the deposits, and the responses, which travel encrypted, open only if this check holds.

Signers prove scores only for attempts that have already passed both tests, so a signature needs about one round of proofs.

## Rules

The rules of [Pingo](../../proofs/pingo.md#8-rules-attacks-and-limits), of [helpers ahead](../../proofs/pingo-helpers-ahead.md#7-rules-and-attacks), of [cores](../../proofs/cores.md#4-the-check) and of [the seeds](../../proofs/seed-engine.md#10-what-dropped-rules-give-away-and-limits) still apply. This design also needs the rules below, and if any one of them is dropped, the key is lost or a false value slips through. A signer's *share* is the part of $`\mathbf{s}_1`$ that it builds from the pieces it holds.

- *The joint test and the check on scores.* If the test is skipped, or if nobody checks a false score, each opened response leans along $`c`$ times the signer's share, and regressing over the responses recovers that share.
- *The noise that hides a score.* Without this noise, the spread of a score reflects the share. The noise is sized only for shares that pass a test on the key, run by the dealer before it sends and by the holder, on both shares that a corner of the triangle can use, and for challenges that pass a public size test.
- *A block of cores opens once,* on true links between the digits of a core, and a pool or batch reads only the seeds that arrived with its key. A block opened twice leaks $`\mathbf{s}_2`$ on it. Blocks and pools do not outlive a restart.
- *Attempts that are scored together enter one batch, just once, and get one reply.* Otherwise two scores under one mask leak their difference, which across many signatures yields the share, and a nonce opened twice exposes $`\mathbf{s}_2`$. A signer closes an attempt on public values only. Closing an attempt while its batch is running makes the batch fail, because an empty entry also gives $`\mathbf{s}_2`$. An attempt closed later, but before its high bits open, closes all attempts that are scored with it, since their common tag would show a linear form of unopened high bits.
- *No proof until all blocks of the attempt have passed and are spent, and no response before the tags are checked.* False high bits or a false low part let through a response that the public test ought to have stopped.
- *No signing step of Pingo, or of its plain form with helpers, runs on the key,* since an open commitment and a response together reveal $`c\mathbf{s}_2`$ under noise that no test covers. A pool is used only for the key and the signers of its batch.
- *A holder tests pairs and triangle for itself, and builds the signing sets in its own code.* If a dealer's pairs and triangle are taken untested, the dealer can hand every piece to the cheaters, and a set of another shape lets $`c\mathbf{s}_2`$ out under small noise. Parameters and both windows also come from the holder's code, and each signer tests the listed scores and the opened low part itself, or a response opens on an attempt outside a window.
- *An approval names the key, the signers and the message,* or a signature appears that nobody approved.
- *With more than 17 holders, the proof of a score needs a wider prime.* The largest entries of the relation are [bounded only](../../proofs/pingo.md#5-lemmas) near $`17\binom{2f}{f}2^{106}`$, the reach of their masks. A sum of two such squares reaches 257 bits at 21 holders and 264 at 25. A prime of 272 bits will do, and pads, keys, weights and the parts of shared values use its full width. If parts are 255 bits wide, each deposit leaks the top 17 bits of a product with the pool's secret multiplier, and the multiplier follows from those bits.

## Security

The argument is a sketch grown from Pingo's.

The rounding on cores is computed by means of [pseudorandom secret sharing](../across/seed-engine.md) over prepared seeds. Its only view of the honest nonces is the sum of their commitments, and a small reserve of noise makes that sum uniform irrespective of the scores. The argument takes the streams of the sharing from KMAC, as a random oracle, and streams from AES add [a term](../../proofs/seed-engine.md#6-the-theorem).

Pingo's tilted draw, the same one that [Glaze's simulator](glaze.md#security) uses, then removes the shift $`c\mathbf{s}_1`$ from the simulated response. As with local tests, the simulator samples the response first and then splits $`\mathbf{Az} - c\mathbf{t}`$ into its high and low parts.

Like $`\mathbf{s}_2`$, the piece that the corrupt parties are missing is uniform on $`[-4, 4]`$. It follows that the MLWE instance is none other than the standard's, and attempts call for no further instance, since the sum of the honest commitments is uniform. The design rests on ML-DSA-65's lattice problems (rung 2), with the hash programmed.

Powers of the secret coin are multiplied the way [Pingo with helpers ahead](../../proofs/pingo-helpers-ahead.md#5-a-secret-first-coin) does it. Key generation without a dealer and the samplers are open. A key generation must never open the image $`\mathbf{A}\mathbf{x}`$ of a piece $`\mathbf{x}`$, since it carries no error and so gives the piece.

Adversaries in the argument are static and classical, and its arithmetic is exact.

## Comparison

Without $`c\mathbf{s}_2`$ in the joint test, fewer attempts fail, so the group can outgrow the limit of Pingo with helpers ahead. It can do this while signing with standard key pieces for the unmodified verifier, on rung 2, with signatures unlimited in number. In that regime it competes with [Nunatak on cores](../test-opened/nunatak-cores.md), another design that opens low bits under a public test.

The gain is tied to the key being held by pairs. A key that any set of signers can use moves the design to rung 3, which is ML-DSA's lattice problems at other parameters. [Serac](serac.md) offers any set of signers a better rung, closer to ML-DSA's own assumptions. Pingo itself is the better choice for groups whose majority stays online.

Finally, the design runs two mechanisms, seed-based multiplication and Pingo's check; signing is computationally heavy for that reason.

## Limitations

- **Any $`f + 1`$ holders recover the key.** A signer that is cloned or reset surrenders the key to the $`f`$ corrupt parties. The dealer can read the key and all seeds up to the moment it erases them.
- **Just $`3 \cdot 2^{f-1}`$ sets can sign.** A 13-of-25 committee gets 6,144 signing sets out of about five million. The pieces can be neither refreshed nor transferred to a new committee.
- **False scores burn cores before any proof is due.** One corrupt signer can anonymously make a batch fail. The absence of one pair stalls the key. Preparing each batch and each pool needs every holder.
- **Signing goes ahead on one honest approval,** and that approval can give rise to several signatures on its message.

## Related designs

The design fuses [Pingo with helpers ahead](pingo-helpers-ahead.md) and [local tests on cores](../test-split/local-cores.md), and adds the tilted draw of [Glaze](glaze.md). Its test of $`c\mathbf{s}_1`$ is joint and secret, and its test of $`c\mathbf{s}_2`$ is public. [A staged nonce](staged-nonce.md) splits the two the opposite way round, and [its swapped form](staged-swapped.md) splits them like this design, minus the helpers.

A core is an [edaBit](../../references.md#edabits), and the key on pairs and a triangle is a cover of [Rime in turns](../../proofs/rime-in-turns.md#1-setting-and-keys). The deposits and the secret coin originate with [Dalskov and Escudero](../../references.md#escudero-dalskov) and [Boyle et al., 2021](../../references.md#bgin21). [Delayed acceptance](../../references.md#delayed-acceptance) is the name for testing a cheap factor before an expensive one. [Quorus](../../references.md#quorus) and [TALUS](../../references.md#talus) round $`\mathbf{w}`$ in secret before the message, and a uniform commitment for a refused attempt is the statistical case of [Devevey et al., 2023](../../references.md#dfps23).

[Cores](../../proofs/cores.md) · [pseudorandom secret sharing](../across/seed-engine.md)
