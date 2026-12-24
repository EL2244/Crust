# Threshold seeds from self-contained lattice votes

This page describes a threshold seed that gives a value for any label from a single set-up. Each vote is verified on its own against a fixed public key of its party, and nothing is published ahead of the labels. The construction builds on the [noisy lattice PRF](seeds-from-one-key.md#three-ways-to-expand-a-key), and the requirements it addresses are those in [what a seed must do](seeds.md).

Threshold BLS gives each view a random value from any quorum of short votes, and anyone can check each vote on its own against its party's fixed public key. A post-quantum threshold VRF would provide the same. The construction here provides all of this except short votes: a vote carries a lattice proof and is kilobytes long. The input is a *label*, such as the number of a view, and labels need not be known in advance.

The value is computed with the noisy lattice PRF. Each party holds a share of one secret key and answers a label with a lattice product plus a little noise. The noise keeps the key hidden, but a single answer with large noise spoils the value, so each vote must carry a proof that its noise is small. A direct proof is long, and a cheap proof is too weak. Two techniques address these problems. First, each party publishes an encryption of its share under a short key specific to that party. This turns the required proof into a proof of decryption under that short key, and the long share never appears in it. Second, the gap left by cheap proofs is closed by a check modulo a second, smaller modulus.

## Setting

Of the $`N = 3f + 1`$ parties, at most $`f`$ may be corrupt, and the value is determined by any $`T = N - f`$ votes. Under the noisy lattice PRF, each party holds a Shamir share of a uniformly random key. For a given label, a party's exact answer is the inner product of its share with the hashed label. The party sends this answer with small noise added, and the value sent is termed its *partial*. A *vote* is a partial together with its proof. Interpolating any $`T`$ partials gives a point close to the inner product of the key itself with the hashed label. The output consists of the high-order bits of that point.

Sharing is done at degree $`T - 1`$ to keep the key hidden until $`T`$ points are known. As a result, a set of $`T`$ votes carries no redundancy. A single vote with large noise alters the output, and there is no way to tell which vote is faulty. Hence each vote has to prove, with respect to public data that determine the share, that its noise is small. Doing so against a commitment to the share is costly, since the share is a long vector of uniformly distributed residues.

## Public keys as key-switching keys

The first technique keeps the share out of the proof. Party $`i`$ draws a short key $`\mathbf{u}_i`$ of its own. It derives this key and the errors of its public key from a secret seed, drawn fresh for this sharing, together with a digest of its share: two shares under one short key and one error would show their difference in the two public keys, and a seed kept for a second committee would open the masks of the old votes. For each power of a digit base, it publishes its share multiplied by that power and encrypted under $`\mathbf{u}_i`$. It also publishes a noisy public image of $`\mathbf{u}_i`$, analogous to $`\mathbf{t}`$ in ML-DSA. The ciphertexts and the image make up the party's public key, referred to here as its *key-switching verification key*.

Anyone can evaluate a label by decomposing the hashed label into digits in the base and taking their inner product with the published key. This yields an encryption under $`\mathbf{u}_i`$ of the party's exact partial, meaning its answer with no noise. Since the coefficients are single digits instead of the full hashed label, the errors inside the encryptions grow much less than they would under multiplication by the label itself. With this in place, a vote needs to show only that its partial is a noisy decryption of that ciphertext. Such a claim involves the short key $`\mathbf{u}_i`$ rather than the share.

Prior to any proof, every value is scaled from the key's modulus down to a smaller modulus $`\hat Q`$, which shrinks the noise as well. Denote this scaled noise by $`\hat e`$. The vote must bound this quantity.

Key switching is due to [Brakerski and Vaikuntanathan 2011](https://eprint.iacr.org/2011/344). Encrypting a share under its holder's short key, together with a proof of decryption, is done in [Gentry, Halevi and Lyubashevsky 2022](https://eprint.iacr.org/2021/1397) (Appendix A.3).

## Bounding the noise with two moduli

Two checks in the vote bound $`\hat e`$, one modulo $`\hat Q`$ and the other modulo a prime $`\hat q`$ dividing $`\hat Q`$. Neither is sufficient without the other, and the same response, a vector over the integers, is used for both.

### The check modulo $`\hat Q`$

A Sigma proof whose three moves are those of an ML-DSA signature, with response $`\mathbf{z} = \mathbf{y} + c\mathbf{u}_i`$, is efficient. Subtracting its answers to two challenges, however, gets one no further than a *relaxed* claim. The claim is not that the noise is short. It is that the noise, multiplied by the difference $`\bar c`$ of the two challenges, is short modulo $`\hat Q`$.

That is too weak. A noise may have a denominator, as $`v/257`$ modulo $`\hat Q`$ does for a suitable short $`v`$. Such a noise is long. For one challenge difference out of 257, however, the product $`\bar c v`$ is a multiple of 257 in the ring, the denominator cancels and $`\bar c`$ times the noise is short. A cheating party can exploit this, passing after about 257 attempts with the value changed.

### The check modulo $`\hat q`$

The prime $`\hat q`$ is a bit larger than $`2^{24}`$, $`2^{25}`$ or $`2^{26}`$. The vote sends not the noise but a *projection* of it, which is the noise multiplied by a hashed matrix with entries in $`\lbrace 0, \pm 1, \pm i \rbrace`$, computed over $`\mathbb{Z}[i]`$ modulo $`\hat q`$ (here a field of $`\hat q^2`$ elements). Unmasked, the projection would carry information about the noise. *Pads* mask it. These are random values that the vote first commits to with a one-time commitment. A handful of hashed linear checks then link the masked projection to the committed pads.

The strongest thing this check can certify is that *twice* the noise is short modulo $`\hat q`$. Where each coordinate of the noise is short or near $`(1 + i)\hat q/2`$, a row of the projection has two possible values up to short terms, enough for the row to be passed with probability at least one half. If the double of the noise is long, a row passes with probability one fifth at best. At a coordinate where the double is long, at most one of the five values of the entry there passes, because two passing values would make the double short at that coordinate. In other words, noise of about half the modulus does get through, but with a short double. This is why the bound is stated on the double. Without help from elsewhere, the check also fails to detect a multiple of $`\hat q`$ hidden in the noise.

The projection is modelled on [Baum and Lyubashevsky 2017](https://eprint.iacr.org/2017/759) and [Lyubashevsky, Nguyen and Plançon 2022](https://eprint.iacr.org/2022/284), and the one-time commitment behind the pads is that of [Lyubashevsky, Nguyen and Seiler 2021](https://eprint.iacr.org/2020/1448).

### Combining the two checks

The check modulo $`\hat Q`$ guarantees $`\bar c\hat e \equiv r \pmod{\hat Q}`$ with $`r`$ short, and the check modulo $`\hat q`$ guarantees $`2\hat e \equiv \varepsilon \pmod{\hat q}`$ with $`\varepsilon`$ short. After the first is doubled and the second multiplied by $`\bar c`$, both speak of $`2\bar c\hat e`$ modulo $`\hat q`$, whence $`\bar c\varepsilon - 2r`$ is zero modulo $`\hat q`$. The parameters must keep this quantity below $`\hat q`$ in size, and then it is zero over the integers. This makes $`\bar c(2\hat e - \varepsilon)`$ vanish modulo $`\hat Q`$. Modulo $`\hat Q`$ the element $`\bar c`$ is invertible, so $`2\hat e \equiv \varepsilon`$ holds there too, and twice the noise is short over the integers.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seeds-vote-proof-dark.svg">
  <img src="../../figures/seeds-vote-proof.svg" width="640" alt="Top: a label's digits and a party's published key give a ciphertext of its exact partial under the party's short key. Below: one response feeds a coarse check modulo the large modulus and a fine check modulo a small prime, and together they bound the noise over the integers.">
</picture>

*One vote. The public key maps any label to a ciphertext under the party's short key. Both checks use the same response, and their bounds merge into one bound over the integers. Here $`\hat e`$ is the noise, $`\bar c`$ a difference of challenges and $`\hat Q`$ the large modulus.*

This step modifies one found in [Esgin et al. 2022](https://eprint.iacr.org/2022/141) (Remark 3, first version) and [Lyubashevsky and Neven 2017](https://eprint.iacr.org/2017/122) (Lemma 3.1).

## Producing and combining votes

A party produces a vote as follows.

1. The label is hashed to a vector, which is then decomposed into digits. Party $`i`$ sends its partial with the low bits dropped. The noise is derived by a PRF from the party's seed, a digest of its share and the label, and it reads neither the message nor the key. While the seed is retained, a share therefore yields a single partial per label.
2. The party forms a commitment to the pads modulo $`\hat q`$.
3. After projecting the noise, it applies rejection sampling and sends the projection masked by the pads.
4. The hashed linear checks bind the projection to the pads.
5. One Sigma step, with response $`\mathbf{z}`$, proves all these statements jointly, relative to the public image of $`\mathbf{u}_i`$. The scheme follows ML-DSA in restarting any attempt that would leak. The coins for steps 2 to 5 are derived from the seed, the party's key, the label, the message if there is one, the partial and an attempt counter, for one mask answered under two challenges exposes $`\mathbf{u}_i`$ and, along with it, the share.

A vote counts as *accepted* if its proof verifies using only the key of the party that produced it. Any $`T`$ accepted votes from distinct parties whose keys all come from the same sharing are combined with Lagrange coefficients. Nothing in a vote names a sharing. That falls to a party's instruction to vote, which names the sharing and serves only that share. Each key, moreover, belongs to one sharing. Absent these rules, a second dealer can copy honest keys into a sharing it deals itself, obtain votes in it and learn a value prematurely. The value that results is a hash of the top bits of twice the sum. The factor of 2 mirrors the check modulo $`\hat q`$, which bounds twice the noise.

The choice of hash inputs is also significant. The hash that gives a vote's projection matrix reads the label, the partial, the commitment to the pads and the masking values, and each later hash reads all that came before it. The projection hash also reads the digest of the voting party's key. This prevents a party that generates its own key from tailoring that key's error to a projection or check it has already observed. Labels, by contrast, are hashed with no key at all. As a result, a value is preserved across late parties and resharing, subject to the limits set out under [key generation](#key-generation). The trade-off is that a party may learn a label's digits before it forms its key, and for that reason the bound on a key's error is stated for worst-case digits.

## Security

The arguments in this section are sketches, for classical queries to the random oracles.

**Small noise.** Every vote accepted under a key of the form above, with small errors, carries small noise. Given answers to two challenges on one first message, extraction yields either the relaxed statement of the check modulo $`\hat Q`$ or a solution to module-SIS. The projection is pinned down by the hashed checks, and the two checks taken together give a single bound over the integers. Under static corruption, votes under honest keys are also unforgeable. Once the honest keys have been swapped for uniform ones, two answers yield a short vector in the kernel of a uniform matrix. The second answers come from rewinding the forger, and this rewinding halves the security level with respect to module-SIS. The vote sizes in [our count](../../code/calc/seeds/vote_costs.py) do not account for that loss, and covering it requires larger module-SIS instances.

**Uniqueness.** If all noise is small, each quorum ends up close to the true point, which is the inner product computed with the key itself. Two quorums can produce different values only if that point is close to a rounding boundary. This makes uniqueness a statistical property, and a committee in possession of the key can search for a label whose point sits close to a boundary.

**Secrecy.** Under static corruption, the argument is a sequence of games that replace the proofs with simulated ones and the keys with uniform ones. It then applies the simulation theorem of the underlying noisy lattice PRF. Its assumptions are module-LWE and module-SIS at parameters other than ML-DSA's, a PRF, random oracles, and a tested public seed not chosen by any party. This places it on rung 3 in our [classification of assumptions](../ground/assumptions.md).

**Adaptive corruption.** For labels fixed independently of the key, uniqueness continues to hold, assuming only module-SIS. This needs a dealer, or else no fresh corruptions during the dealing of the key. The bound on the noise that the check proves is much wider than what an honest vote requires. In the static argument that width is granted only to the $`f`$ corrupt votes, whereas the adaptive claim requires parameters that grant it to every vote.

Showing secrecy under adaptive corruption is more difficult. After a game has replaced a party's key with a uniform one, it cannot supply that party's secrets if the party is corrupted. For this reason the argument guesses which parties keep real keys. In addition, it needs samplers whose random coins a simulator can recover from their outputs, which is a premise on the samplers. Corruption during the dealing of the key is not covered.

## Key generation

No dealer is needed to generate keys. The parties deal random values through the asynchronous sharing of [Shoup and Smart 2024](https://eprint.iacr.org/2023/536) (section 7). A record on the chain selects which dealers count: it names $`T`$ distinct dealers, each with a digest that fixes its dealing.

After this, it must be checked that each public key encrypts the true share with small errors. To allow this check, the committee holds each share a second time, in a sharing of degree $`f`$, and every party's short key is shared the same way. An exact sum-of-squares test, with binary random projections that rule out a wrap around the modulus, reduces the claim to a set of linear claims about these shared values. Each party checks those claims exactly at the point assigned to it, as is done for the [committee-checked seed](checked-seeds.md), and echoes the proof only if they hold. A key counts once the reliable broadcast of its proof, which needs $`T`$ echoes, has completed. The challenges of the test hash the record on the dealers, the party, its public key and a commitment to its shared values. If they omit the key, a cheater picks it after the challenges and has a false share accepted. A party makes one such proof per session, on fresh coins, because a second one on the same masks gives exact equations on its short key. Afterwards the committee erases the second sharing, the shares of the short keys, the dealt values and the keys of the links that carried them, since $`f + 1`$ shares of a short key give that key and, through the public key, the party's share. An outsider cannot check a key by itself and accepts the keys based on signatures from $`f + 1`$ parties.

Erasure has to be handled with care, and what follows is a sketch. When the values dealt to a party fail their check, that party files a complaint. The other parties answer with the values dealt to them, which they are required to keep for that purpose. Under the asynchronous sharing, a party that has seen no complaint is never told that it may stop waiting for complaints. For this reason we add a rule that closes the window for complaints seven message delays after a party sees the dealers chosen, which covers a complaint and its answers. When the window closes, the party erases its own dealings with their coins, the values dealt to it and the keys of the links that carried them, since these give the key from fewer than $`T`$ stores. With that rule, every honest party obtains its share provided that clocks are accurate and that, until seven message delays after the last honest party sees the dealers chosen, messages between honest parties arrive on time and no honest party is down. If only asynchrony is assumed, the question is open.

Before a party has erased, what it stores, combined with the data of the corrupt parties, reveals the key. Erasure does not close this exposure. After erasure, the party's stored data continue to reveal the share of every late party it has not yet seen join. Hence, if $`f`$ honest parties are late, the data stored by a single party, with those of the corrupt parties, still reveal the key.

Resharing transfers the key to a new committee. $`T`$ old parties deal their shares to it, and the new parties check each dealing by the same test against the dealer's old public key. Every new key comes from a fresh seed, also for a party on both committees, since a seed that is kept opens the masks of the old votes, and with them the old share. It keeps every value whose point is not close to a rounding boundary, provided the first committee's parameters also cover the new one. Whether votes stay secret across a resharing is an open question. If a resharing stalls, it terminates with an abort record, and the network is able to force or delay that record. A new party's stored data, combined with what the corrupt parties hold, reveal the key until that party has seen the record. Should messages within the new committee fail to arrive on time, $`f`$ honest members may be shut out for good once the old shares have been erased. In that case the key stops working when the corrupt parties fall silent.

## Implementation requirements

**No second partial for a label.** Under no circumstances may a party send two partials for one label, not even after a disk loss. If two runs on the same label and message differ because of a fault, whether in a stored key or in the arithmetic, they can expose a single mask under two challenges, and with it the share.

**Sampler precision.** Any Gaussian sampler used inside a vote must be precise enough for the number of votes a party casts. For the noise of a partial at $`2^{64}`$ votes per party, tables at 64 bits fall short, but tables at 96 bits cut at 11 deviations are enough.<sup>[computed](../../code/calc/seeds/vote_proof_terms.py)</sup> A carelessly built convolution leaves a ripple modulo its multiplier that rejection sampling fails to remove. When such a sampler drew the response's mask, 1,000 votes on three keys exposed the share.<sup>[measured](../../code/calc/seeds/vote_mask_residues.py)</sup>

## Exact uniqueness under encryption

If the PRF is evaluated under homomorphic encryption, the true value sits at the centre of a rounding bin, so uniqueness becomes exact. Such a construction is expensive. It depends on assumptions on rung 4a, needs a dealer to generate its keys, and has every voter and verifier evaluate the PRF under encryption for each label, on evaluation keys tested against the dealer's hash: a ciphertext handed in from outside would turn $`T`$ partials into a decryption under the shared key. This form is a sketch. It follows the structure of [Boneh et al. 2018](https://eprint.iacr.org/2017/956) (section 2.2).

## Related work

This design produces a value for any label without publishing anything in advance. The [split seed](seeds-from-one-key.md) and the [committee-checked seed](checked-seeds.md) do the reverse and publish data beforehand for windows of views. That keeps their votes to a few bytes, but it requires the views to be known in advance. The drawback here is size. A vote is much longer than a BLS partial signature, with the response $`\mathbf{z}`$ making up the bulk of it. No light client can store the keys of all parties.

In the single-party setting, [Esgin et al. 2022](https://eprint.iacr.org/2022/141) divide a lattice VRF proof into a relaxed long part and an exact short part. They observe that relaxed noise breaks uniqueness.

The most closely related threshold construction is the lattice verifiable oblivious PRF in section 7 of [Albrecht and Gur 2024](https://eprint.iacr.org/2024/1459). It is designed for a constant threshold and keeps one copy of the key per set of signers.

Proofs of a noisy partial decryption under a shared key originate in [Bendlin and Damgård 2010](https://eprint.iacr.org/2009/391). The classical vote accompanied by its own proof appears in [Cachin, Kursawe and Shoup 2000](https://eprint.iacr.org/2000/034). [Libert, Stehlé and Titiu 2018](https://eprint.iacr.org/2018/927) use homomorphic signatures to make a lattice distributed PRF robust, but they do not give concrete sizes.
