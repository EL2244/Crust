# Tracked Moulin: identifiable abort with $`T - 1`$ corrupt parties

Here we sketch how identifiable abort could be given to an MPC signer whose $`T`$ parties may include $`T - 1`$ corrupt ones. The design extends [unaided Moulin](moulin-unaided.md), which should be read first. We present it as an open problem because its security argument is a sketch in which some steps are still open, and it depends on [unproved premises](../../proofs/moulin-tracked.md#1-model-and-assumptions) about the scheme itself.

In unaided Moulin a single cheater can spoil every run without being identified. Under an honest majority, a false share shows up as [a point off a polynomial](moulin-majority-identify.md); $`T`$ additive shares, by contrast, carry no redundancy. *Tracked Moulin* pairs a nonce and a rejection test like those of unaided Moulin with an extra layer for assigning blame. Unaided Moulin borrows its signing steps from tracked Moulin, leaving that layer out.

One step, the *commit round*, splits the life of a nonce in two. Until that round no value depends on the key, which makes it safe to open a failed run. Once it has passed, nothing may be opened, and each party must instead be able to prove what it sent (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-tracked-life-dark.svg">
  <img src="../../figures/moulin-tracked-life.svg" width="640" alt="A batch runs 17 rounds on a random mask in place of the key. If it fails there, parties reveal their seeds and the coordinator replays them. After the commit round the key enters in one proved message, and each later failure is settled by proofs on committed shares.">
</picture>

Figure 1. A batch comprises 17 rounds that do not involve the key, the commit round and the key step. Replay resolves failures ahead of the commit round, and proofs resolve the later ones.

## Preprocessing without the key

Until the commit round, the batch multiplies the nonce by a uniform mask $`\mathbf{r}`$ rather than by the key $`\mathbf{s}`$. This is what allows a failed batch to be *replayed*. At the outset each party commits to a single seed. Every message it sends is a function of that seed and of the coordinator's replies up to that point. Proofs, with the commitments of the proof system, are exempt, as is the token that heads each message. If the batch fails, the parties reveal these seeds and the coordinator re-executes each party on the replies it had sent that party. The coordinator copies the proofs and tokens. These draw on a second seed, which is never opened and from which the one-time key of the commit round is derived as well. With authenticated links, the earliest message that differs pins down its sender. The technique comes from [Ishai, Ostrovsky and Zikas, 2014](https://eprint.iacr.org/2015/325).

The commit round follows only when all checks of the batch have passed. In it every party hashes its transcript, signs the hash under both an ML-DSA-87 identity key and a [one-time key](late-leaks.md), and erases its seed as part of that step. A party never both reveals its seed and signs. Collectively, the $`T`$ signatures therefore attest that no honest party's mask was opened.

The key first enters after this point, in the *key step*. Once it holds the signatures of all $`T`$ parties on its own transcript, a party sends $`\mathbf{s}^{(i)} - \mathbf{r}^{(i)}`$ with a zero-knowledge proof tying it to its commitments to its share and its mask. Summed over the parties, these give $`\mathbf{s} - \mathbf{r}`$, which is uniform. From it, purely local computation rewrites products with $`\mathbf{r}`$ as products with $`\mathbf{s}`$. The method is Beaver's trick, which [Dalskov et al., 2020](https://eprint.iacr.org/2019/889) apply to make ECDSA preprocessing independent of the key.

## Release by accept labels

Unaided Moulin releases $`\mathbf{z}`$ under its [cover](cover.md), so the coordinator is handed either $`\mathbf{z}`$ or noise. The noise that follows an honest rejection is indistinguishable from the noise that follows a deviation, and blame can be assigned only by distinguishing the two. That is why tracked Moulin releases $`\mathbf{z}`$ by *accept labels*.

Party $`i`$ holds a random label $`K_i`$ for the attempt and a secret key $`\Delta_i`$ for the batch. It encrypts its share of $`\mathbf{z}`$ under $`K_i + \Delta_i`$. The two labels lie on a line with secret slope $`\Delta_i`$: $`K_i`$ is its value at 0 and $`K_i + \Delta_i`$ its value at 1. The parties open one point on this line, placed at the *masked verdict*

```math
\hat{b} = b + \varkappa\,\delta
```

in which $`b`$ is the accept bit, $`\delta`$ is the MAC check on the $`v`$ the coordinator returned, and $`\varkappa`$ is a secret random multiplier drawn for the attempt. In an honest run $`\delta`$ vanishes and $`\hat{b}`$ equals the accept bit. After a deviation, $`\hat{b}`$ is uniform. The check $`\delta`$ is computed under $`\Delta`$, the batch's MAC key, which nobody knows and which is distinct from the keys $`\Delta_i`$. A cheater who knew $`\Delta`$ could otherwise force $`\delta`$ to zero on an altered $`v`$ and get a refused $`\mathbf{z}`$ released. The commitment $`\mathbf{w}`$ does not need such a check, as it opens from seeds whose hashes the batch has fixed, and every party checks each seed against its hash.

Preprocessing shares the product of each $`\Delta_i`$ with each quantity that $`\hat{b}`$ depends on, mirroring the pairwise MACs of [Bendlin et al., 2011](https://eprint.iacr.org/2010/514). The parties can use these to send shares of $`K_i + \Delta_i\hat{b}`$. A true accept makes this point the accept label, a true reject makes it $`K_i`$, and a deviation makes it an unrelated third point (Figure 2). The hashes of both labels are fixed in advance, and by checking against them the coordinator can tell an accept, a reject and a deviation apart.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-tracked-labels-dark.svg">
  <img src="../../figures/moulin-tracked-labels.svg" width="640" alt="A party's labels lie on a line with a secret slope. A true reject reveals the point at 0 and a true accept the point at 1, which decrypts the response. After a lie the masked verdict is random, and the revealed point gives neither label.">
</picture>

Figure 2. When the slope of a line is hidden, one of its points tells nothing about any other.

Another way for a coordinator to deviate is to show two honest parties different values. To rule this out, each pair of parties holds a secret vector. One party adds to its label share the product of this vector with a hash of its view, and the other subtracts the product with a hash of its own view. The two terms cancel only if the views are equal. The wire labels of authenticated garbling ([Wang, Ranellucci and Katz, 2017](https://eprint.iacr.org/2017/189)) are shares of a bit times each party's key, and [Garillot et al., 2021](https://eprint.iacr.org/2021/1055) release a Schnorr share under the MAC of a true value.

## Proofs after the commit round

In the course of the batch, each party commits to all the shares it will keep, and random linear checks bind these commitments to the values in the MPC. If the labels match no verdict, or an accepted attempt does not end in a valid signature, the coordinator makes one request for proofs that the messages sent follow from the committed shares. A party answers once. It answers a request on its response only if the request carries the party's own accept label and its response encrypts to what it sent; without these two tests a lying coordinator can [obtain a rejected response](../../proofs/moulin-tracked.md#7-what-dropped-rules-give-away).

One step lies outside these proofs. In moving the nonce from $`P`$ to $`q`$, each party [rounds its share](nonce-from-signs.md) with Gaussian noise it has drawn, and the claim that this noise is short has no cheap proof. Cut and choose takes care of this step. A party commits to 38 *pieces*, each a random vector with its rounding, intended for 30 attempts. The coordinator opens 8 of them at random, and those never go into an attempt. A false piece is either caught in this *audit* or spoils one attempt without anyone being named. It falls uniformly among the 8 audited pieces and the 30 that serve, which [limits what a cheater can do](../../proofs/moulin-tracked.md#4-identifiable-abort). If the coordinator keeps [three duties](../../specs/moulin-tracked.md#9-blame-in-a-session) in running the audits, a cheater spoils on average at most $`30/8 = 3.75`$ attempts for each audit that it fails or skips, including audits of batches that are still open or were lost when the coordinator restarted. The security argument, including this bound, is [a sketch](../../proofs/moulin-tracked.md) with [open steps](../../proofs/moulin-tracked.md#6-what-is-open). The identification persuades the coordinator and nobody else, which is all that [ROAST](../ground/yardsticks.md) needs to choose the next signing set.

The products are made with depth-one BGV encryption, the method used in the preprocessing of SPDZ ([Damgård et al., 2012](https://eprint.iacr.org/2011/535)) and in [unaided Moulin's engine](preprocessing-engine.md).

## Guarantees and cost

Whenever the coordinator is honest, its coins are fresh, its links are authentic and its replay reproduces each honest party's run byte for byte, an honest party is never named. A run that fails ends with a named party, a silent party, an honest failure or a spoiled attempt. Silence is not punished. A party that falls silent is left out and never named, and a batch serves one signer set, so it cannot go on without that party. A network that drops messages can make an honest party skip an audit.

Corruption is static. Stored seeds may [leak later](late-leaks.md), and a party whose seed leaks counts among the $`T - 1`$. Three rules guard the key. An attempt serves one session and only moves forward through its rounds, since [a repeated stage gives the key](../../proofs/moulin-tracked.md#7-what-dropped-rules-give-away). Reused randomness or a cloned process can expose a party's long-term share alongside good signers. After either event, that party [counts as corrupt](../../security/randomness-other.md) for as long as the key lives. No resharing is offered, as [a variant of it leaks the key](../across/key-leaks.md).

Commitments to every stored value, three kinds of proofs, audits, one-time signatures and [seven groups of assumptions](../../proofs/moulin-tracked.md#1-model-and-assumptions) make the blame layer heavy. In view of that weight, [unaided Moulin](moulin-unaided.md) does without the layer and makes [a lighter one](moulin-unaided-identify.md) optional. [Gyre](../test-opened/gyre.md) sidesteps the problem by correcting false shares when an honest majority and $`f`$ spare parties are available.

## Related work

In general MPC, [Baum, Melissaris, Rachuri and Scholl, 2024](https://eprint.iacr.org/2023/1548) join the same two tools, a compiler in the style of Ishai et al. and pairwise MACs, and all honest parties in their protocol agree on the cheater. Something akin to release by accept labels appears in two other signers. [Beskar, 2026](https://eprint.iacr.org/2026/3023) is an honest-majority signer in which each party encrypts its share of $`\mathbf{z}`$ under a key that opens only if the tests pass (rejection protocol). [Triptych, 2026](https://eprint.iacr.org/2026/3084) encrypts each share of $`\mathbf{z}`$ under the accept label of a garbled test (online phase, step 7).
