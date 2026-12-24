# The cover: conditional release from one-time MACs

The cover is the [conditional release](../across/conditional-release.md) that unaided Moulin uses. It builds on [the single-scalar test](one-scalar-test.md). Each party adds a mask, computed from its MAC shares, to its share of $`\mathbf{z}`$. The masks cancel if and only if the MAC check would have passed. The response opens only if the attempt passed and neither a party nor the coordinator falsified an opened value. Otherwise the sum is a uniform string, except with probability $`2^{-131.7}`$.

## Setting

The scalar test leaves the parties with $`\mathbf{w}`$ and $`v`$ opened, shares of the hidden accept bit $`[b]`$, and a share of $`\mathbf{z}`$ each. The adversary may corrupt the coordinator and all but one of the parties. Neither a rejected $`\mathbf{z}`$ nor one that hinges on a falsely reported $`\mathbf{w}`$ or $`v`$ may ever be revealed.

## The check value

The MACs are those of SPDZ ([Damgård et al., 2012](https://eprint.iacr.org/2011/535)), in the version given by [Damgård et al., 2013](https://eprint.iacr.org/2012/642). Alongside a shared value $`[x]`$ the parties also hold shares of $`\Delta x`$, for a secret key $`\Delta`$ that is itself shared. Throughout, a prime marks a value as the coordinator reported it. For a reported $`x'`$, party $`i`$ computes $`(\Delta x)^{(i)} - x'\Delta^{(i)}`$, and the parties' terms add up to $`\Delta(x - x')`$. For a correct opening this MAC check vanishes. For an incorrect one it is uniform if the key is unread, in the sense that nothing else has revealed information about $`\Delta`$.

Each attempt must check the opened $`\mathbf{w}`$, the opened $`v`$, and the claim $`b - 1 = 0`$, with $`b`$ summed over the cells that the reported $`v'`$ admits. Shares live modulo $`P`$, Moulin's 44-bit prime. With MAC keys in so small a field, a false value would pass with probability $`1/P`$. The keys instead come from the extension field $`\mathbb{F}_{P^3}`$, which has about $`2^{131.7}`$ elements, and all the terms are summed into a shared check value

```math
\delta = \sum_{j} \Delta_j (w_j - w'_j) + \Delta_v (v - v') + \Delta_b (b - 1).
```

Here $`j`$ runs over the blocks of $`\mathbf{w}`$, and no two blocks share a key. Since a checked value is a public part plus a linear form in preprocessed masks that carry MACs, parties compute their shares of $`\delta`$ locally. (The public part of $`\mathbf{w}`$ was [fixed before the message](moulin-unaided.md#preprocessing-and-key-loading) and enters no check.)

A genuine pass gives $`\delta = 0`$. If not, some error term is nonzero, with an unread key as its coefficient. That makes $`\delta`$ uniform, with probability $`P^{-3}`$ of being zero.<sup>[Lean](../../lean/Moulin/Cover/Main.lean#L8 "Moulin.mac_check")</sup>

## Why the check value is not opened

Opening $`\delta`$ by summing its shares in public does not work. The last to speak, if corrupt, could cancel the honest shares and thereby have a refused response released. In a run with a cheater speaking last, this releases all refused responses, while the cover releases none. A lying coordinator does the same even when no party is corrupt.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> SPDZ avoids this by having the parties commit to their shares in one round and open them in a second. With the coordinator relaying all messages, both rounds also need an echo, in which each party confirms to each of the others that it saw the same list. A third round follows for $`\mathbf{z}`$.

In the cover these three rounds become two, with neither commitment nor echo. Further, the verdict stays hidden until $`\mathbf{z}`$ is sent, so that [approval can wait for the last round](moulin-unaided.md). The bound loses 1.35 bits for this.<sup>[proof](../../proofs/moulin-unaided.md#8-approval-at-the-last-round)</sup>

## One-time MAC keys

Reusing one key for many checks is a hazard in itself. [Kyster et al., 2025](https://eprint.iacr.org/2025/789) report that SPDZ implementations can leak a global key when several checks run under it concurrently.

A related attack works against [one of our designs](moulin-steps.md#step-1-wrapped-response-with-dealt-mac-keys). There, each party checks tags on responses under a personal long-term key. The responses are [wrapped](../test-opened/wrapped-response.md). They consist of two preprocessed vectors, which the signing key shifts by $`8c\mathbf{s}_1`$ and by $`-16c\mathbf{s}_2`$ before they are opened. A MAC key is a vector of 2,816 elements of a field of degree six over $`\mathbb{Z}_q`$, matched one to one with the coefficients of $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$.

If there is no dealer, a corrupt party can use two MAC keys: one at setup, for the tags on the signing key, and the other in preprocessing, for the tags on the prepared vectors. The party now knows the difference between its two keys. From the tags of each attempt it can compute the inner product of that difference with $`(8c\mathbf{s}_1, -16c\mathbf{s}_2)`$. Each such inner product is one field element, that is, six linear equations over $`\mathbb{Z}_q`$ in the signing key. The public key fixes $`\mathbf{s}_2`$ in terms of $`\mathbf{s}_1`$, and so the 1,280 coefficients of $`\mathbf{s}_1`$ are all that is unknown. Solving for them succeeds after 214 attempts but not after 213, and no honest check fails along the way.<sup>[measured](../../code/calc/security/attacks-gyre-unlinked-mac-keys.py)</sup> The count of 214 holds for one corrupt party with ideal setup and preprocessing, and the attack is pure linear algebra.

Unaided Moulin avoids this by using one-time MACs. Each key comes from preprocessing and is used for one opening in one attempt. In this way nothing that a later check depends on can be learned from a failed or concurrent check. A second benefit of independent keys is that the terms of $`\delta`$ can simply be added. If all checks used one key, they could only be combined with random weights that the parties toss jointly. Long-term keys are gone except for one, on the stored share of the signing key. It is checked when [a batch or a resharing loads the key](moulin-unaided.md), and always under one-time keys.

## Construction of the mask

We want shares of a vector that is zero if $`\delta = 0`$ and, otherwise, uniform on the 1,280 coefficients of $`\mathbf{z}`$. Multiplying $`\delta`$ by fresh keys gives such vectors. Each such product has two secret factors, and we compute it with Beaver's trick ([Beaver, 1991](https://doi.org/10.1007/3-540-46766-1_34)). If $`\delta - \phi`$ is public and $`\hat{\Delta}\phi`$ was shared in advance, the parties compute $`\hat{\Delta}\delta = \hat{\Delta}(\delta - \phi) + \hat{\Delta}\phi`$ locally. With three values modulo $`P`$ from each fresh key, about $`1280/3 \approx 427`$ keys are needed.

The form of the construction comes from a cost saving. In our [preprocessing engine](preprocessing-engine.md), a key times one element of $`\mathbb{F}_P`$ amounts to three products modulo $`P`$, and a key times a full element of $`\mathbb{F}_{P^3}`$ to nine. To keep the cost at three products, each key is multiplied only by an element of $`\mathbb{F}_P`$. A nonzero $`\delta`$ can have a zero coordinate. To handle that, $`\delta`$ is first extended to many values, among which at most two vanish. Next the products are combined in such a way that two zeros are harmless. The cover is built in three steps.

1. A random $`[\phi]`$ in $`\mathbb{F}_{P^3}`$ comes from preprocessing. The parties open $`\delta - \phi`$, each sending 17 bytes. The sum is uniform, so it hides both the keys and the verdict. The value $`\delta'`$ is $`\phi`$ plus the sum that the coordinator reports. If the attempt truly passes and the sum is reported correctly, $`\delta' = 0`$. A sum misreported by the coordinator, or a false claim, makes $`\delta' \ne 0`$, except with probability $`P^{-3}`$.
2. We interpret the three coordinates of $`\delta'`$ as the values at 1, 2 and 3 of a polynomial of degree at most two over $`\mathbb{F}_P`$. Its value at $`j \le 429`$ is written $`\mathsf{Ext}_j(\delta')`$. Such a polynomial, if nonzero, has at most two zeros among these points. By linearity of the extension, $`\mathsf{Ext}_j(\delta')`$ equals $`\mathsf{Ext}_j(\phi)`$ plus a public value. For each point, preprocessing also shares a one-time key $`\hat{\Delta}_j`$, along with its product with $`\mathsf{Ext}_j(\phi)`$. Each party now holds a share of $`\hat{\Delta}_j \cdot \mathsf{Ext}_j(\delta')`$, and no further messages were needed.
3. The product of a key in $`\mathbb{F}_{P^3}`$ and a value in $`\mathbb{F}_P`$ has three coordinates, so from the 429 points come three lists of 429 products. Each list goes through a public $`427 \times 429`$ Vandermonde matrix, which maps its 429 products to 427 values. Any 427 columns are invertible, so the result is uniform if at most two products vanish. This gives three times 427, or 1,281, values, enough to cover $`\mathbf{z}`$.

The extension and the folding are each necessary. Without the extension, a zero coordinate of $`\delta'`$ (probability $`2^{-42.3}`$) puts 422 sums of the honest response in the clear. Without the folding, a zero row (probability $`2^{-35.2}`$) puts three of its values in the clear. With 428 points in place of 429, two zero rows (probability $`2^{-71.3}`$) reveal two linear functions of the honest response on a rejected attempt. The runs that test this use a judge to force these events. If the extension is left out, the judge also tells the adversary which coordinate is zero, and with 428 points it tells which two rows are.<sup>measured: [cover](../../code/calc/security/attacks-moulin-unaided-cover.py), [online](../../code/calc/security/attacks-moulin-unaided-online.py)</sup>

A party sends its share of $`\mathbf{z}`$ plus its share of the cover, modulo $`P`$. The shares of $`\mathbf{z}`$ all lie in $`[0, q)`$, and this keeps their sum below $`P`$. After adding modulo $`P`$ and reducing modulo $`q`$, the coordinator holds either $`\mathbf{z}`$ or a uniform string. On a pass, the integer sum of the shares is also visible to the coordinator. That is the reason each party re-pads its share of $`\mathbf{s}_1`$ when a batch loads the key ([specification](../../specs/moulin-unaided.md), [proof](../../proofs/moulin-unaided.md)).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-cover-dark.svg">
  <img src="../../figures/moulin-cover.svg" width="640" alt="The check value is extended to 429 points, each point is multiplied by a key of its own, and a matrix folds the products onto the coefficients of z. A zero check value gives a zero cover, so z opens. Any other value vanishes at two points at most and gives a uniform cover, which hides z.">
</picture>

**Figure 1.** A zero check value gives a zero cover, and any other check value a uniform one. The panels draw only a few of the points and coefficients. The curve stands for a polynomial of degree at most two over $`\mathbb{F}_P`$.

## Security and cost

Preprocessing of keys and masks is modelled as ideal. Focus on one honest party, and let a computationally unbounded adversary hold the shares of all other parties and choose every value that this party receives. According to the cover lemma, the party's final two messages can be simulated from its share of $`\mathbf{z}`$ on a true pass and from nothing in any other case. The simulation error after $`Q_s`$ interleaved attempts is bounded by $`Q_s P^{-3}`$.<sup>[Lean](../../lean/Moulin/Cover/Main.lean#L15 "Moulin.conditional_release")</sup> For $`2^{60}`$ attempts the bound evaluates to $`2^{-71.7}`$. The term is statistical. Attempts without an honest participant do not enter it, and it does not grow with computing power. [Unaided Moulin's bound](moulin-unaided.md) has a larger term of the same kind, owing to the checks in preprocessing.

A coordinator facing several honest parties could show each one a different view. To guard against this, each online message comes with a [pad](moulin-unaided.md#communication-through-the-coordinator), and pads cancel out only among parties whose views match. If the pads ignore the view, two requests on one attempt uncover $`\mathbf{w}`$ without common consent, in 4 of 4 attempts.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> The security of this step comes from ML-KEM, which establishes the pairwise keys, from a PRF and from a collision-resistant hash.<sup>[proof](../../proofs/moulin-unaided.md#7-from-the-protocol-to-the-signing-functionality-game-6)</sup>

In each attempt the cover consumes 429 keys and 429 masks. These account for 1,287 of the attempt's 86,000 products.<sup>[computed](../../code/calc/moulin/counts.py)</sup> In the online phase it adds a round of 17 bytes. Sending the shares of $`\mathbf{z}`$ modulo $`P`$ in place of $`q`$ enlarges the final message from 3,680 to 7,040 bytes.

## Limitations

The cover conceals why an attempt aborts. An honest rejection, a lying party and a lying coordinator are all followed by uniform strings that look the same. A cheater reaches this outcome from any of the four rounds, in the last by adding a uniform vector to its message.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-online.py)</sup> An abort therefore singles out no one. This lack of identifiable aborts is [the main limitation of unaided Moulin](moulin-unaided.md). [An added layer](moulin-unaided-identify.md) lets an honest coordinator tell a rejection apart from a lie. It employs a second check value and calls on the attempts still in doubt.

The cover performs no check on $`\mathbf{z}`$. No MAC authenticates the shares of $`\mathbf{z}`$, leaving a corrupt party free to shift $`\mathbf{z}`$ by a vector known to it. The result is a spoiled signature but no abort. In one run, none of 8 attempts ended in a signature.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-online.py)</sup> The [proof](../../proofs/moulin-unaided.md) is the basis for the claim that such a shift reveals nothing. By contrast, a fault in an honest party can shift $`\mathbf{z}`$ by a secret amount, and that can reveal the key: the loss of a nonce term puts the key in the hands of $`T - 1`$ cheaters.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-online.py)</sup>

The lemma takes corruption to be static, the honest party being fixed from the outset. [Adaptive corruption](../across/adaptive.md) is the subject of [a distinct proof](../../proofs/adaptive-moulin-unaided.md), which models the PRF as a programmable random oracle.

## Related constructions

[Graupel's lock](graupel-lock.md) builds the same mask from module-LWE samples under FHE and applies it to short strings rather than to $`\mathbf{z}`$. [Majority Moulin](moulin-majority.md) has no need of a mask. Under an honest majority an opened bit is correct, which lets its signers open $`b`$ and then send or withhold their shares. Beskar ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)) and Triptych ([Li et al., 2026](https://eprint.iacr.org/2026/3084)), two published signers, similarly release $`\mathbf{z}`$ only on a pass. [Conditional release](../across/conditional-release.md#costs) compares them with the cover.

A [three-round variant](../../specs/moulin-unaided-three-rounds.md) of unaided Moulin drops the round in which $`\delta`$ is opened under a mask. The portion of the check that does not need the reported $`v'`$ goes out together with $`v`$; the final round supplies the remainder. Each party masks its share with the hash stream of a short seed, and the cover is applied only to the seeds. In this variant, hiding relies on a random oracle.<sup>[proof](../../proofs/moulin-unaided-three-rounds.md); for models, [Lean](../../proofs/moulin-unaided-three-rounds.md#7-what-is-covered)</sup>

The cover follows the pattern of conditional disclosure of secrets ([Gertner et al., 1998](https://doi.org/10.1145/276698.276723)). In that setting, a secret is masked by a random multiple of $`x - x_0`$ unless $`x = x_0`$ ([Aiello, Ishai and Reingold, 2001](https://doi.org/10.1007/3-540-44987-6_8), section 3.1; [Laur and Lipmaa, 2007](https://eprint.iacr.org/2005/378), Protocol 1). The receiver there picks $`x`$, whereas in the cover the condition is itself a shared secret.

## Files

[Specification](../../specs/moulin-unaided.md) (sections 5 and 8), [proof](../../proofs/moulin-unaided.md), [Lean](../../lean/Moulin/Statement/Cover.lean), [code](../../code/moulin/unaided).
