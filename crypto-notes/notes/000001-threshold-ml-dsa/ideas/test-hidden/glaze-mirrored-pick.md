# The mirrored pick

The mirrored pick is a modification of [the pooled pick](glaze-pooled-pick.md) for Glaze on [the narrower key](glaze-narrower-key.md). Each nonce comes with one secret random sign, and the distances in all secret comparisons are multiplied by it. Under the sign, coarse comparisons achieve exact selection probabilities on average, so the exact 49-bit comparison of the pooled pick can be dropped, and a nonce passes in five or seven rounds after the message on one or two levels, with two more rounds for each further level. A second change, independent of the first, lowers the traffic of the preprocessing mechanism by letting each party send just the carry digit of its decryption term.

## Selection in the pooled pick

The pooled pick settles both which challenge a nonce answers and whether the nonce passes at all. A nonce is tested against $`K`$ challenges simultaneously. Each challenge carries a score $`\theta`$, and rejection sampling answers it with probability proportional to its weight $`e^{\theta}`$. Placed end to end, the weights form intervals along a line. The parties hold secret shares of a point $`u`$ on that line, and the challenge to answer is the one whose interval contains $`u`$. A point $`u`$ beyond the last endpoint selects no challenge, and in that case the nonce is discarded.

To find the interval, the parties must compare the secret point with interval endpoints, and all these comparisons are on secret values. The pooled pick splits this into two stages. It first searches on a coarser weight for each challenge, called the *envelope*, and then makes one exact comparison that reads 49 secret bits. That exact comparison is the longest step of the pooled pick.

It cannot simply be made coarser: a comparison reading fewer bits shifts each endpoint by a small amount that the adversary knows. This makes some challenges come up a little more often than rejection sampling allows, and over many signatures the bias lets the key be recovered.

## Coarse comparisons under a secret sign

The parties compare the point $`u`$ with an endpoint $`S`$ by opening $`u - S`$ under a mask $`r`$ and comparing the opened value with the top bits of the mask, which are kept secret. The low bits of the mask are not read at all. In effect the comparison tests $`u`$ against $`S`$ shifted by an offset $`x`$, and this offset is public, being a function of the opened value. Say, in decimal and leaving wrap-around aside, that $`u - S + r`$ opens as 37. Then $`u`$ lies above $`S`$ precisely when $`r \lt 37`$. A test that reads only the tens digit of $`r`$ asks instead whether $`r \lt 40`$, that is, whether $`u \gt S - 3`$, and here $`x = -3`$.

A *cell* is the range of the unread low bits, and a finer cell forces a comparison to read more bits. When the scheme runs, the low part of the mask is a sum of small inputs contributed by all parties, which spreads the offsets over about two cells. A mask built from bits covers every residue modulo the prime except one, which leaves the opened value missing one residue that depends on the secret. Each party's input hides that residue with [a further uniform part of 34 bits](../../lean/MirroredPick/Statement/Mirror.lean#L65), which the masks of the pooled pick lack. For the pooled pick, which has no such part, making up for the missing residue costs [0.6 to 1.4 bits](../../code/calc/variants/pooled_mirror_lemmas.py) over $`2^{68}`$ nonces with 7 to 16 comparisons each. The two endpoints of an interval shift by different offsets, and the comparisons see a length that is off by the difference of those offsets; that part of the length is not weighted in the way rejection sampling demands.

A secret sign $`\sigma \in \{+1, -1\}`$ corrects this. Under the mask the parties open $`\sigma(u - S)`$, and before the verdict is opened they multiply it by $`\sigma`$. Up to the missing residue, the opened value is uniform for either sign and carries no information about $`\sigma`$. For $`\sigma = +1`$ the comparison asks whether $`u \gt S + x`$; for $`\sigma = -1`$ it asks whether $`u \ge S - x`$. Applied to the decimal example with $`\sigma = -1`$, the same opened 37 is $`S - u + r`$. There the test $`r \lt 40`$ amounts to $`u \lt S + 3`$, and once corrected by the sign the verdict asks whether $`u \ge S + 3`$. The two signs, each taken with probability one half, shift the endpoint by equal amounts in opposite directions, and the expected length of each interval is its true length (Figure 1). An interval of length 1.0, say, with its lower endpoint shifted by $`+0.03`$ and its upper one by $`-0.02`$, measures 0.95 under one sign and 1.05 under the other. On a line of length 25 its probability of selection is $`1.0/25`$, the probability that rejection sampling prescribes.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-mirrored-line-dark.svg">
  <img src="../../figures/glaze-mirrored-line.svg" width="640" alt="Three rows show one line with four intervals. In the first row the sign is plus, and a coarse test moves each end by a known shift. In the second the sign is minus, and each end moves the other way. In the third row, the mean of both, each interval has its true length.">
</picture>

**Figure 1.** How a coarse comparison moves interval endpoints. One sign shifts each endpoint by a known offset, and the other shifts it by the same amount the opposite way. The drawing greatly exaggerates the offsets relative to their actual size.

The sign adds next to no overhead, since it is multiplied into values that were prepared before the message. The point also turns with the sign. On a line of length $`R`$ the parties draw $`\sigma(u - R/2)`$ rather than $`u`$. As a result, under the two signs their small inputs to the point shift the start of its range in opposite directions, as the offsets do, and no comparison at the start of the first interval is needed. With a point that does not turn and no such comparison (the pooled pick makes one), the cheaters' inputs would [move the probability of the first challenge](../../code/calc/variants/pooled_mirror_lemmas.py). The sign does, however, impose one condition. Intervals must never be shorter than the offsets, lest their endpoints cross. The shortest interval belongs to the least likely challenge, whose score must be given room to fall around 14 standard deviations beneath its mean if the ends are to cross with [a chance under 2<sup>−141</sup>](../../code/calc/variants/pooled_mirror_lemmas.py). The cell size follows from the need for that weight to hold around two cells. The cell size in turn decides how many bits of its mask a comparison reads, a number that grows if the key is generated from seeds for small groups.

These bits are read using quadratic characters, the same method used in [the pooled pick's search](glaze-pooled-pick.md#envelope-and-exact-test). In a character test, an affine form in some of the secret bits is multiplied by a secret factor, the product is opened, and a check shows whether the opened value is a quadratic residue modulo the prime. Two or three such tests read the bits in one round. For the verdict, the number of residues among them is reduced to its parity and combined with public bits such as the top bit of the opened distance.

## Signing in five rounds

With coarse comparisons now giving exact probabilities, the two-stage search of the pooled pick is no longer needed. Each challenge need only enter the line with its exact weight $`e^{\theta}`$, and that weight comes from one masked opening. For a prepared mask $`m`$, the parties open $`y = \theta + m`$, and $`e^{\theta} = e^{y}e^{-m}`$ factors as a public number times a prepared exponential of the mask.

Being read from a table indexed by secret bits, the prepared exponential tracks the mask only in steps, with 32 steps making up a doubling of the weight. If the mask were a whole number of steps, the score modulo a step would show through. The parties avoid this by each adding six small uniform values to the mask, all of them smaller than a step. The table lets them through. A public constant takes out their mean, leaving a random factor of about one in the weight. For a fixed $`y`$, the mean of this factor over the six values of one honest party moves with the score by [a relative 2<sup>−47</sup> at most](../../code/calc/variants/pooled_mirror_lemmas.py). The pool's coin toss forces these six as it forces the latent vectors: a party commits to an index for each value, the toss shifts each index by an amount of its own, and the batch proof has one more row for each. An honest party's values stay secret. Without the shifts, corrupt parties could choose them so as to inflate all weights until the intervals run past the end of the line.

After the message is known, a nonce passes through five steps of one round apiece:

1. Reveal the commitment and derive the $`K`$ challenges.
2. Open the scores, each under its mask. This makes all interval endpoints linear in shared values.
3. Under their masks, open the signed distances $`\sigma(u - S)`$ from the point to the endpoints under test, and with them a check of all earlier openings.
4. Open the character tests under a [MAC-derived mask](cover.md) that cancels only if the distance under test and each previous opening were correct. A point past the last endpoint means the nonce is thrown away.
5. Release the response under keys that open only if none of the openings was wrong.

The five rounds assume that the endpoints are all tested in one go. Two or three nonces are run in parallel to save rounds, given that around half of the nonces drop out at or before step 4, and any of these that the signature does not use has its preprocessed values used up. A request for step 1 may mark another nonce in the pool for discard. It may never mark the nonce it reveals, which, if marked, would run on wiped preprocessed values, and whose response, once released, would then disclose the key.

A multi-level search repeats steps 3 and 4, testing fewer endpoints but over more rounds. When 16 challenges fall into four groups, the first level tests the endpoints of the four groups, and the second tests the three endpoints inside the group where the point lies. That comes to seven endpoints in seven rounds, where testing all endpoints at once means 16 in five.

[A lower bound](../../proofs/lower-bounds/pick-rounds.md) gives a partial answer to whether a pass can take fewer than five rounds. Its scope is designs that have a pass at the eighth challenge or later and whose verdicts are revealed as one plain value, in the clear or as a zero. Inside that class, any shorter path needs either thousands of preprocessed values per nonce or a masked response sent even on misses. The verdict here is not one plain value but a parity of character tests, and for verdicts of this kind the question is open.

## Envelope search for many challenges

Many challenges make an exact exponential for each one wasteful, at [about four times the bytes](../../code/calc/variants/pooled_mirror_line.py) of the challenge's envelope. Starting at 16 challenges, the envelope comes first. The envelope's scores take one round, against two for the pooled pick. A search over the envelope intervals narrows the challenges to a small group. Only that group gets exact exponentials, and the signed comparison makes the choice inside it. Done this way, the pick takes at least eight rounds.

## Cheaper products in preprocessing

The second change does not depend on the secret sign. It is about the [preprocessing mechanism](preprocessing-engine.md) that fills the pool. The pool is a store of preprocessed values, each under a MAC, and a signer set takes its nonces from it.

For the $`T`$ signers, the mechanism assembles a shared product out of one decryption term from each party. Modulo a large ciphertext modulus, the sum of the terms is a small number. In the unmodified mechanism each party sends the term itself under a mask. The terms are already shares of the product, though, up to how many times their sum wraps around the modulus. That lets a party hold its term back and transmit just its leading digit in base $`T`$, a few bits, and the coordinator replies with the wrap count.

Three parties with modulus 100 and product 7 might hold terms 62, 81 and 64. Each party reports which third of the modulus contains its term, numbering the thirds from 0, and the digits are 1, 2 and 1. In total the digits make four thirds. Rounding down removes less than a third from each term, which places the sum of the terms between 133 and 233. That sum is just over a multiple of 100, and in this interval the multiple has to be 200. After one party subtracts 200 from its term, the sum of the three terms is 7. Base $`T`$ works in general for the same reason: with less than one modulus dropped across the $`T`$ digits, the sum falls in a window that has a unique multiple of the modulus.

In practice a party first adds a fresh mask to its term, then reads off its digit, and at the end subtracts the mask from its share. The mask is small next to the modulus and hides the term from $`T - 1`$ corrupt parties. Once masked, the sum may also come out just below a multiple of the modulus, and one party adds half a digit before reading its own to allow for this.

Bringing a value under a MAC involves one ciphertext slot, two products and one opening. The change cuts a party's term of each product to one digit, about four bits at 17 signers, and leaves the rest as it is. The constants and assumptions are the same. The argument is [the mechanism's proof, modified](../../proofs/engine-carries.md).

## Security

The argument for the five steps above, over one level or more, is given here as a sketch. It proceeds along the lines of [the pooled pick's](../../proofs/glaze-pooled-pick.md). [Lean](../../lean/MirroredPick/THEOREMS.md) formalizes individual steps (the signed comparison, the character tests, the masks and the carries) but not a bound on forgery. The variant that starts with an envelope search is an open case, and an argument for it would assume the mechanism's layout, its MACs and the batch proof. For the simulator, a nonce can end in one of two ways: it passes at some challenge $`k`$, or it never passes. The probabilities of these outcomes are functions of the corrupt parties' values and public factors, with no further inputs. Other openings are uniformly distributed, and a verdict is not opened until all the values feeding into it have been checked.

The argument aborts on any of three rare events:

- endpoints that cross, where an interval is shorter than its offsets;
- interval lengths whose sum is large enough that a distance wraps around the prime;
- a score that the exponential table does not cover.

One further term is delicate. Near the end of the line an interval that has room for an offset can reach past it, and the probabilities there are slightly too small. The sketch leaves this shortfall unbounded. A bound needs a tighter check of keys and more public tests on the $`K`$ challenges that a nonce keeps.

The proof for the pooled pick had one more thing to account for: the small offset that its exact last comparison leaves. With no such comparison in the mirrored pick, that term disappears and the reduction is tighter.

The model is the pooled pick's: groups of up to 17 signers, in which all but one may be statically corrupted; a coordinator that is not trusted; a key dealt for a list of signer sets; on each signer's disk, a count of starts that is never rolled back; and a pool held in memory for one signer set. If misbehaviour is detected, the signers abort without identifying any party.

## Cost and comparison

The mirrored pick runs on ML-DSA-87's verifier with the narrower key. Its aim is not that of a standard ML-DSA-65 signature. The key is nominally at category 5, but its estimated level is that of ML-DSA-65. On the ML-DSA-65 verifier proper the scores are wider. The wider scores give the least likely challenge a markedly smaller weight and force the cells to be finer. A comparison then reads many more bits, and for large sets this eats the saving in bytes.

Compared with [joined Glaze](glaze-joined.md) and [Glaze with a tossed proof](glaze-tossed-proof.md) on the narrower key, the gain lies in bytes received: no proof of a score travels after the message, so a signer does not download one from each other signer. The mirrored pick also requires its pool, which each new signer set fills before its first signature and which is amortized only over many signatures by that set.

## Dealerless key generation

A dealerless form obtains its key through [the pooled pick's key generation](glaze-pooled-keys.md), with seeds for groups of three to six parties. With such a key, MLWE with continuous errors underpins the signature's own distribution, and key generation brings ML-KEM-1024 and ML-DSA-87 into the machinery. Any $`T`$ of the $`N`$ parties are then able to sign, each signer set from a pool that belongs to it. The options match those of the pooled pick. A check on what each signer holds either runs in advance on all sets, or runs late, or does not run at all because the bounds on those holdings leave enough slack. The pooled pick could not widen these bounds past a premise on its exact last comparison. Lacking such a comparison, the mirrored pick can skip the check with less slack. [A renewal](glaze-renewal.md) of such keys exists in outline.

[Glaze with a lasting engine key and single-sample commitments](glaze-lasting-samples.md) accommodates a signer set that is named late. It needs no pool for each set, and pays for this with a large set-up among all parties.

## Limits

The sign $`\sigma`$ must be kept secret forever, so its shares and all shares formed from them are erased when the nonce ends. If it becomes known, even after the response, the offsets cease to cancel, and the response is left with a known offset. Each nonce draws a fresh sign, because one reused across many nonces would become known.

As in the pooled pick, a cloned or reset signer loses the MAC key and its share. Adaptive corruption is handled only through a guess. Fixed-point samplers, identifiable abort and quantum queries are unresolved.

## Related work

Analog-to-digital converters swap the inputs of a comparator according to a random sign and correct its output, a technique named [chopping](https://doi.org/10.1109/TCSI.2005.852198). In that setting the sign is known. A secret sign hides the result of the comparison of [Damgård, Geisler and Krøigaard](../../references.md#dgk07) in the form of [Erkin et al.](https://doi.org/10.1007/978-3-642-03168-7_14), and [BLISS](../../references.md#bliss) masks the direction of a shift under such a sign. Recovering the wrap count from the top bits of shares is credited to [Algesheimer, Camenisch and Shoup](../../references.md#acs02).

See also [the pooled pick](glaze-pooled-pick.md), [dealerless key generation](glaze-pooled-keys.md), [the carry-based products](../../proofs/engine-carries.md) and [the lower bound on rounds](../../proofs/lower-bounds/pick-rounds.md).
