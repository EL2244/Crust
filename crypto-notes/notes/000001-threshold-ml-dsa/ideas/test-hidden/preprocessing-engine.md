# Preprocessing for unaided Moulin

The subject of this page is the preprocessing behind [unaided Moulin](moulin-unaided.md). It is secure against $`T - 1`$ corrupt signers and generates millions of shared random signs and shared products from messages that the coordinator sums.

Unaided Moulin evaluates each signature as one circuit over shared values, and it needs only one of its $`T`$ signers to be honest to stay secure. All nonlinear work of a batch is done before the message arrives. That work is made of shared random signs (values of $`\pm 1`$ known to no party) and shared products, and it can be organised so that none of it involves the key. This calls for a source of correlated randomness that stays secure with one honest signer and whose cost does not rise with the size of the group. [SPDZ](https://eprint.iacr.org/2011/535) set the pattern of additive shares with MACs, but its published preprocessing either proceeds pairwise or cannot run without a joint key from a setup.

The construction on this page combines four ideas:

1. Because its sessions carry nothing of value until one final check, everything up to that check may leak.
2. Each party uploads ring-LWE ciphertexts under secrets that last one session, and the noise in each ciphertext is that party's shares. The coordinator adds the ciphertexts up.
3. From two summed ciphertexts, one masked decryption yields shares of the product of what they encrypt.
4. Since the session secrets are fresh, narrow masks hide them. A long-term secret would demand noise flooding.

With 17 signers, each party sends approximately 1.9 MB per attempt, on a ring considerably bigger than ML-DSA's.

## Preprocessing that leaks until a final check

Standard preprocessing protects each value from its creation on, so no ciphertext may be used until it comes with a proof. Our sessions start with nothing of value. Their computations run on fresh random values, and wherever the circuit will later need the key, a random mask is put in its place.

This lets us aim at a weaker functionality, *ideal preprocessing that leaks until its check*. Before one *final check*, the adversary may learn and choose all the shares. If an honest party passes the check, three properties hold: all opened values were correct, all products are exact, and one honest party's shares are uniform over all shares consistent with what was opened, leaving the adversary knowing no more of them than the openings determine. A failed session is discarded, and the stored key is loaded, under the masks, only after a pass.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-engine-dark.svg">
  <img src="../../figures/moulin-engine.svg" width="640" alt="One batch of preprocessing. Upload, products and openings run on fresh random values and may leak entirely. One final check closes this part. A session that fails it is thrown away. Only after a pass is the stored key loaded, under masks.">
</picture>

**Figure 1.** A batch of preprocessing. Everything before the final check may leak, because the stored key is loaded only after it.

This preprocessing can do without a *budget of failed batches*, a cap on how many failures a group tolerates before it stops, since a failed session leaks nothing that lasts. A budget is necessary when a cheater can make passing the check hinge on a guess about a value later combined with the key. That happens with [sign chains](preprocessing-ladder.md#sign-chains), which accept such a leak and cap it; uncapped, these guesses reveal the key.<sup>[measured](../../code/calc/variants/tested_bits_inputs.py)</sup> [Lindell's two-party ECDSA](https://eprint.iacr.org/2017/552) halts at the first abort, so its budget is one, and [dual execution](https://www.cs.umd.edu/~jkatz/papers/SP12.pdf) permits one leaked bit per run.

In Majority Moulin the same property is put to another use: a batch that fails before touching the key can be [opened whole and replayed](moulin-majority-identify.md), and the replay shows who deviated.

## Demand of one attempt

The shared values are residues modulo the 44-bit prime $`P`$. Dividing a shared random value by a square root, modulo $`P`$, of its opened square leaves a $`\pm 1`$ that nobody knows: a [secret sign](nonce-from-signs.md). Each coordinate of the nonce is built from 22 signs.

Signs are the dominant cost. They make up 73% of all products that the preprocessing must supply for one *attempt*, one nonce used with one challenge. That share makes the cost of one hidden sign the best yardstick for comparing preprocessing mechanisms.<sup>[computed](../../code/calc/moulin/counts.py)</sup> The table below breaks down everything an attempt demands. The noise $`E`$ and the mask $`r`$, with the cells of $`r`$, are components of unaided Moulin's circuit. The mask named in the second row is the one that stands in for the key.

| Per attempt | Count | Use |
|-|-|-|
| random signs | 62,716 | 22 per coordinate over the 2,816 coordinates of the nonce, 764 for the noise and the mask |
| products of field elements | 8,448 | two per coordinate of the nonce, and one with the mask that stands in for the key |
| products of bits | 1,165 | the noise $`E`$, the mask $`r`$ and its cells |
| products with MAC keys | 13,554 | 4,518 values, each under a key in $`\mathbb{F}_{P^3}`$ |

## Shares and products from ring-LWE

The preprocessing runs on ring-LWE in the ring $`\mathbb{Z}[U]/(U^{16384} + 1)`$. Four primes, of 50, 34, 34 and 46 bits, multiply to its ciphertext modulus, 164 bits altogether, and $`P`$ is not one of them. Modulo $`P`$ the ring splits into 16,384 *slots*, a consequence of $`P \equiv 1 \pmod{2^{15}}`$. A ring element packs 16,384 values modulo $`P`$, and additions and multiplications act on them independently.

Party $`i`$ draws a short session secret $`\mathsf{sk}^{(i)}`$ and sends ring-LWE samples $`\mathsf{a}_j\mathsf{sk}^{(i)} + \mathsf{nz}_j^{(i)}`$. The $`\mathsf{a}_j`$ are public, and the noise is several times wider than $`P`$. The samples make up the party's *upload*. Noise of this width is nearly uniform modulo $`P`$, so its slots can do duty as party $`i`$'s shares of 16,384 random values. The parties encrypt nothing else.

Adding the samples falls to the coordinator, who is not trusted. Summed over all parties, the session secrets and the noise terms give $`\mathsf{sk}`$ and $`\mathsf{nz}_j`$, and the samples give $`\mathsf{b}_j`$. These satisfy $`\mathsf{b}_j - \mathsf{a}_j\mathsf{sk} = \mathsf{nz}_j`$. So $`\mathsf{b}_j`$ encrypts the shared values under the summed secret, and $`\mathsf{nz}_j`$ is the *phase* of this sum. Falsifying the sum achieves nothing beyond what a cheater's sample could. A false sum plays the role of one extra share held by the cheaters.

Shorter samples are possible. From its sample, each party subtracts the residue of that sample modulo the 50-bit prime factor of the ciphertext modulus. What leaves the party is then a multiple of that prime, so the remaining 114 bits suffice to send each slot. The subtracted residue is uniform and at most about $`2^{49}`$ in size. It joins the party's noise and lifts the noise's standard deviation from $`7.66P \approx 2^{46.8}`$ to about $`2^{48.3}`$ (the residue adds $`2^{100}/12`$ to the variance), which is still far below the modulus.

The shortened message tells nothing new, because it is a function of the full sample that the party would otherwise send. After the proof invokes ring-LWE to make the sample uniform, the residue is independent of the noise modulo $`P`$. The share modulo $`P`$ is therefore left uniform. The proof's bounds take the larger noise into account.

Earlier work contains these pieces. Section 8.3 of [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) lets a message be the residue of the noise. Section 3 of [Asharov et al., 2012](https://www.iacr.org/archive/eurocrypt2012/72370479/72370479.pdf) adds ciphertexts under the sum of their keys.

Products of shared values come from multiplying two of the equations $`\mathsf{nz}_j = \mathsf{b}_j - \mathsf{a}_j\mathsf{sk}`$ together:

```math
\mathsf{nz}_j\mathsf{nz}_k = \mathsf{b}_j\mathsf{b}_k - (\mathsf{a}_j\mathsf{b}_k + \mathsf{a}_k\mathsf{b}_j)\,\mathsf{sk} + \mathsf{a}_j\mathsf{a}_k\,\mathsf{sk}^2 .
```

For honest values, the left side stays far below the ciphertext modulus. Reduced modulo $`P`$, it is the slot-wise product of the shared values. On the right are three terms: a public one, one linear in $`\mathsf{sk}`$ and one in $`\mathsf{sk}^2`$. The linear term splits into summands that individual parties hold. The term in $`\mathsf{sk}^2`$ does not split this way.

Two rounds at the start of each session therefore take care of this term. They produce a *joint key*, opening $`\mathsf{sk}^2`$ under masks by means of a second session secret $`\mathsf{uk}`$. With the joint key, the product becomes a public term plus one term per party, linear in that party's own secrets. The two rounds are shaped like the relinearization key generation of [Mouchet et al., 2021](https://eprint.iacr.org/2020/304). A similar shared product of the secrets appears in [Baum et al., 2020](https://eprint.iacr.org/2020/970), where it converts two ring-LWE ciphertexts into shares of the plaintext product.

From there, a product costs one masked decryption. The product round consists of the *product messages*. Each is one party's term under noise and under a fresh mask modulo $`P`$. Their sum gives the product plus all the masks, modulo $`P`$. One party adds this value to its negated mask, and the negated masks then constitute shares of the product. Zero masks in a slot open the product of that slot.

In particular, pairing a ciphertext with itself opens the square of a shared random value. That value divided by a root of the square is a sign. Products of bits reduce to squares through the identity $`xy = ((x + y)^2 - x - y)/2`$, valid for bits $`x`$ and $`y`$. Here the parties rely on a *square pair*: a shared random value and shares of its square, with the square kept hidden. They open $`x + y`$ minus the random value and obtain shares of $`(x + y)^2`$ from it. Square pairs were introduced by [Damgård et al., 2013](https://eprint.iacr.org/2012/642), and the same paper derives shared bits from opened squares in this setting.

Squares therefore make up most of the products in a batch, and the others pair two different ciphertexts. For one sign, the outlay is a ciphertext slot and a product slot, about 20 bytes.<sup>[computed](../../code/calc/moulin/engine_layouts.py)</sup>

## Narrow masks instead of noise flooding

A product message is a decryption share and reveals a linear function of the party's secret, with noise added. For a long-term secret, the situation in [Graupel](graupel.md), that noise must smudge the signal (drown it) for the key's lifetime. By a Rényi bound, for $`2^{64}`$ sessions a Gaussian flood whose width is $`2^{36}`$ to $`2^{40}`$ times the signal's length is sufficient for a loss of one bit down to a tenth of a bit at $`2^{-128}`$ ($`2^{36.3}`$ and $`2^{39.6}`$), and at half that width the flood is too narrow. For floods to match the preprocessing theorem's factor and additive term over those sessions, 1.0003 and $`2^{-66.7}`$, they must grow to $`2^{47}`$. Our narrow masks measure $`2^{0.7}`$ times the signal's length for products (a mask of $`2^{125.7}`$ for a signal of $`2^{125.1}`$) and $`2^{11.3}`$ times for the sums that the final check opens (a mask of $`2^{142.4}`$ for a signal of $`2^{131.1}`$).<sup>[computed](../../code/calc/moulin/engine_floods.py)</sup>

Our secrets are fresh, and none of them appears in more than four kinds of such messages. For secrets like these, narrow noise is adequate. We regard the Gaussian masks as hints, each hint being a noisy linear equation in the secret (not to be confused with the hint in a signature). With all the hints in hand, the secret's distribution is a narrower Gaussian. The secrets' standard deviation is 4.2, and a component of deviation 3.2 that no hint depends on is available to the LWE reduction.<sup>[proof](../../proofs/moulin-unaided-engine.md#3-tools)</sup>

The idea is the one behind [Hint-MLWE](https://eprint.iacr.org/2023/623), whose Theorem 1 shows that MLWE is hard even with noisy linear hints on its secret. The unused part that theorem leaves is narrower than our 3.2, and the theorem fixes the hint weights up front. Our weights instead come from sums of the adversary's choosing. Working on threshold Regev decryption, [Hwang et al., 2026](https://eprint.iacr.org/2026/1585) reduce the adaptive case tightly to MLWE.

Our lemma is statistical, and the ciphertext noises fall under it as well. Their residues modulo $`P`$ are the shares, which must not lose their uniformity. The lemma breaks such a noise into that residue, $`P`$ times a hard part of deviation 3.2, and $`P`$ times everything else. The hints are free to narrow that last part. The residue is left uniform, and the hard part is where ring-LWE applies.

Within this preprocessing, floods of $`2^{36}`$ to $`2^{47}`$ on the product shares, also on the sums of the final check, or also with rejection on the projections would widen the modulus from 164 bits to between 169 and 203 bits. They would also grow a batch of 32 at 17 parties from 61.7 MB to anywhere between 63 and 75 MB. Set against these floods, narrow masks save 3 to 18% of the bytes. The saving is 3 to 10% (60.5 MB for narrow masks, 62 to 67 MB for floods) if the digits of the check, its bound and the prime removed from messages are chosen anew on both sides. Adding floods on the projections would bring the total to 85 to 93 MB, or in the region of 75 MB with these choices. This rough count does not change the ring degree or the joint key's narrow masks, and it takes no account of hardness.<sup>[estimated](../../code/calc/moulin/engine_floods.py)</sup>

## The final check

The final check is there to establish two things: that the summed secrets and noises are short, which guarantees that no product wrapped around the ciphertext modulus, and that each opened value is correct. It takes the form of one three-move proof, which all parties give collectively on the summed messages. Each party commits to masks, a public challenge comes next, and the parties then reply with short values.

On shortness: the product round has already opened, under masks, random projections of the sums, computed with matrices whose entries are 0 and $`\pm 1`$. The proof ties these projections to the uploads. If a projection is short, then apart from a tiny probability the values it projects are short.

To show correctness, the parties draw three random weightings of all the values opened up to this point. Each opened value is a known linear function of the phases $`\mathsf{nz}_j`$ and of the decrypted products, so a weighted sum of the opened values must equal the same weighted sum of the phases and of their products. The parties prove this equation using their shares of $`\mathsf{sk}`$ and of the masked $`\mathsf{sk}^2`$ opened by the joint key.

Checking happens modulo the 164-bit ciphertext modulus, but the equation must hold over the integers if it is to hold modulo the 44-bit $`P`$ too. Summed over millions of slots, a 44-bit weight times a product of two phases, itself near 100 bits, reaches the size of the ciphertext modulus. If each weight were used in one piece, a cheater with long phases would get false products through with probability $`2^{-114}`$, $`2^{-102}`$ and $`2^{-92}`$ per run at 3, 17 and 128 parties, in place of $`2^{-131.7}`$ ($`2^{-127}`$, $`2^{-112}`$ and $`2^{-95}`$ if the bound on opened sums is kept).<sup>[measured, scaled](../../code/calc/security/attacks-moulin-unaided-check.py)</sup> Such weights would moreover outgrow their masks, to the point that most honest runs at 128 parties would fail. To avoid both problems, each weight on a product is written as eight digits in base 45, ranging from $`-22`$ to 22, with one equation proved for every digit.

In the first equation the weights on single phases stay in one piece, since a weight times one phase is small. The equation for a digit produces one sum. That sum is opened under masks of about $`2^{155}`$ contributed by each party, and the check rejects any opened sum above a fixed bound. Under that bound the equation of a digit stays below half the modulus, with about half a bit to spare at 128 parties ([2<sup>162.5</sup> against 2<sup>163</sup>](../../code/calc/moulin/engine_figures.py)), which rules out wrapping. Next the parties recombine the eight sums modulo $`P`$, where the masks are drawn to cancel, and a false opened value gets through this step with probability $`P^{-3}`$.<sup>[proof](../../proofs/moulin-unaided-engine.md#5-a-false-value-fails)</sup>

The proof is modelled on the joint proofs on sums of HighGear ([Keller, Pastro and Rotaru, 2018](https://eprint.iacr.org/2017/1230), section 4) and of its refinement [TopGear](https://eprint.iacr.org/2019/035). We take the projections from [Gentry, Halevi and Lyubashevsky, 2022](https://eprint.iacr.org/2021/1397) and [Lyubashevsky, Nguyen and Plançon, 2022](https://eprint.iacr.org/2022/284); the tail bound is [Lemma 5 of our proof](../../proofs/moulin-unaided-engine.md#3-tools).

The simulator must get hold of the cheaters' shares without rewinding. For this, each party uploads an escrow of its session secrets, in which they are encrypted by module-LWE under a public matrix output by a hash, so that nobody can decrypt them. The proof equips the matrices of corrupt parties with trapdoors, much as the dual-mode encryption of [Peikert, Vaikuntanathan and Waters, 2008](https://eprint.iacr.org/2007/348) does with its common string and [DOTT](https://eprint.iacr.org/2020/1110) with its hashed commitment key.

Planting trapdoors only at corrupt parties forces the proof to know them in advance, yet the committee of a resharing may be named late. Each key generation or resharing runs a coin toss that selects the matrices of later sessions, and in this way the trapdoors follow the committee. Key generation itself reads fixed matrices, so there the proof needs the committee to be named at the start. Moraine's [extractable digest](../aggregate/extractable-digest.md) plants a trapdoor in hashed matrices by the same means.

In a session, the secrets hide one another in an acyclic chain. A module-LWE secret hides the escrow of the two ring secrets $`\mathsf{sk}`$ and $`\mathsf{uk}`$. Next, $`\mathsf{uk}`$ hides the part of the joint key that carries $`\mathsf{sk}`$, and $`\mathsf{sk}`$ hides the noises, which are the shares. The proof takes them out in that order, each before the values it hides. This way no secret is ever encrypted under itself, and the proof makes no circular-security assumption.

**Theorem (preprocessing).** Let there be $`T - 1`$ static corruptions, a corrupt coordinator and a classical adversary. Begin with the probability of an arbitrary event after the final check, under the ideal preprocessing that leaks until its check. For each run, add five ring-LWE terms and, for each key generation or resharing of the key, 256 module-LWE terms. Next, multiply by $`\exp(2^{-75.7})`$ and add $`2^{-130.7}`$, again per run. The final quantity upper-bounds the probability of the event under the real preprocessing. The theorem's assumptions are random oracles and the size caps of [the main proof](../../proofs/moulin-unaided.md), which accounts for pair keys, commitments and trapdoors.<sup>[proof](../../proofs/moulin-unaided-engine.md#1-setting-and-statement)</sup>

The Lean development proves a bound of this form with six ring-LWE terms per run, two module-LWE terms per run and honest party, and 32 more per party for the trapdoors, for a model that has ideal channels, echoes, tosses, run nonces and reference string, and committees fixed in advance.<sup>[Lean](../../lean/MoulinUnaided/Statement/Engine.lean#L101 "MoulinUnaided.Engine.Claim")</sup> Absent from the model are the pads on openings and the derivation of coins from a long-term secret. No theorem bounds the running time of the reductions, and none applies the bound to the code.

## Costs

A batch provides for 32 attempts. At 17 signers a party sends 61.8 MB, that is 1.9 MB for one attempt.<sup>[computed](../../code/calc/moulin/costs.py)</sup> Of that amount, 61.7 MB goes out by the time the final check ends, the bulk of it the upload and the product messages; the table splits this figure by part.<sup>[computed](../../code/calc/moulin/engine_layouts.py)</sup>

| Part of the batch | MB that one party sends |
|-|-|
| 167 ciphertexts | 39.0 |
| 176 products of ciphertexts | 17.3 |
| openings | 3.2 |
| all other fields | 2.1 |

Between 3 and 128 signers the total sent changes by 3% or thereabouts, while the bytes received climb from 57 to 70 MB.<sup>[computed](../../code/calc/moulin/costs.py)</sup> Such a batch costs a party in the region of 20 seconds on one core.<sup>[measured](../../benchmarks/designs/moulin-unaided.md)</sup>

A batch is 20 rounds long. Rounds 1 to 16 belong to the preprocessing, and five of these are the final check mentioned above.

The smallest session involves two ciphertexts and their product. There a party sends 2.7 MB over ten rounds and spends between 0.9 and 1.2 seconds of one core, for groups of 2 to 17 signers.<sup>[measured](../../benchmarks/designs/moulin-mpc.md)</sup>

## Limitations

Products need a modulus of 164 bits. At a modulus this large, the mechanism that produces the signature is built on ring-LWE of degree 16,384, a much bigger ring than the one in ML-DSA. Ring-LWE here means [rung 4a](../ground/assumptions.md#the-rungs): a separate problem with a history of study, and one assumed whatever the key itself rests on. [Other preprocessing mechanisms](preprocessing-ladder.md) are nearer to ML-DSA, yet heavier in bytes. [A key that lasts](moulin-lasting.md) shifts the preprocessing onto MLWE with different parameters and does away with most of the fixed cost of a session, but not with the cost of each signature. Before it can be used, all $`N \le 32`$ parties must run a set-up together, and it needs a store on disk.

Widths and moduli are sized for upper limits of 128 parties, 176 ciphertexts and 192 products of ciphertexts, and some have [a margin below a hundredth of a bit](../../proofs/moulin-unaided-engine.md#8-what-the-numbers-rest-on).

A small prime inside the ciphertext modulus would be a weak point. Four equations tie each projection to the uploads. A claim wrong modulo one prime $`p`$ of the ciphertext modulus but right modulo the rest passes all four with probability $`p^{-4}`$. Trials of the four equations on lists of claims at $`p`$ = 3, 5 and 7 agree with this.<sup>[measured, scaled](../../code/calc/security/attacks-moulin-unaided-check.py)</sup> A 26-bit prime would bring this to $`2^{-104}`$ in one run, and to $`2^{-40}`$ over $`2^{64}`$ runs. If an engine uses such a prime to drop low bits, the coordinator could shift the summed ciphertexts by multiples of the other primes and mend the projection. From an honest party's product messages one could then read its session secret modulo $`p`$, and a pass of the check would lay its key share bare at loading.<sup>sketch</sup> For this reason no prime in our modulus has fewer than 34 bits.

Random draws must all be fresh. Given that a session may by design reveal all its values, a party must never repeat its randomness or answer a round twice: both a repeat and a cloned party lead to recovery of the key.<sup>measured: [repeat](../../code/calc/security/randomness-moulin-unaided-engine.py), [draws](../../code/calc/security/attacks-moulin-unaided-draws.py)</sup>

One cheater can make any session fail. A false share aborts the batch at the final check or when the stored key is loaded.<sup>measured: [batches](../../code/calc/security/attacks-moulin-unaided-failed-batches.py), [signing](../../code/calc/security/attacks-moulin-unaided-online.py)</sup> Before the final check, a failure could be opened and replayed; after the stored key is loaded, it cannot. In neither case does the base protocol name a cheater, and an [optional layer](moulin-unaided-identify.md) deals with both. [A sketch](moulin-unaided-named.md) adds certificates for third parties, and these depend on the cheater's answer.

## Products by carries

With [products by carries](../../proofs/engine-carries.md) the product messages change: a party retains its term of a hidden product and transmits about four bits. In the batch above, the product messages for the 176 products drop from 17.3 MB to 12.5 MB,<sup>[computed](../../code/calc/moulin/costs.py), less [the saving](../../code/calc/variants/engine_carries_saving.py)</sup> and the same theorem applies.<sup>[proof](../../proofs/engine-carries.md)</sup> In Lean this is proved for a model in which all sessions use carries, digits are exact and openings have no pad.<sup>[Lean](../../lean/MoulinUnaided/Carries/Main.lean#L15 "MoulinUnaided.Carries.realizes")</sup> The crate offers this form [as an option](../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional).

## Files

[Specification](../../specs/moulin-unaided-engine.md), [proof](../../proofs/moulin-unaided-engine.md), [Lean](../../lean/MoulinUnaided/Statement/Engine.lean), [code](../../code/moulin/mpc).
