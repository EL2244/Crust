# Appendix I. Details for signing devices

This appendix gives the attacks, repairs and proofs of [Chapter 13](../13-signing-devices.md) in full, and ends with two more things that a wallet should check. It assumes the description of SHRINCS in [Chapter 11](../11-shrincs.md), and its proofs follow the steps and notation of [Appendix G](g-many-keys.md). The scripts run on our own [`shrincs.py`](../scripts/shrincs/shrincs.py), and give the same output on the reference code.

## Pruning

In a [post](https://conduition.io/cryptography/hypertree-pruning/), conduition warns that a pruning signer and a standard one, or two that prune differently, must not share a secret key. This section measures the consequences of a shared seed.

The pruned signer in [`pruning.py`](../scripts/shrincs/pruning.py) keeps the first 128 of each tree's 512 one-time keys, and fills the rest of the tree with pseudorandom nodes. That leaves one few-time key in $2^{10}$. The cut to a third of the signing work in Chapter 13 refers to a heavier pruning, to one in $2^{13}$, which requires 540,000 hashes at five for each randomizer tried ([`reconcile.py`](../scripts/frontier/reconcile.py)).

The attack needs only two things of a pruning method: that it changes the roots that some layer signs, and that it keeps SLH-DSA's derivation of secrets. We attack the top layer, which has the fewest keys. If pruning starts only at the third layer, the attack moves to the second, whose $2^{18}$ one-time keys sign two roots, and two signers have an even chance of sharing one after about 430 signatures each.

**Finding a pair.** If two signers differ only below the top layer, their public keys match, so a restore appears to succeed. Otherwise the public keys differ but share their public seed, by which an observer can match them. Our pruned signer and an unpruned one share a top-layer key with probability 5% after five stateless signatures each, and 52% after 20.

With the same shape of stateful tree, they also share their stateful root and every stateful one-time key. A wallet that treats its different public key as unused state reuses a key with its first stateful signature, at the cost given [below](#leave-room-for-an-exhausted-state).

**Forging.** This is the grafting attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102), which the specification cites for faults. Given two signatures under one top-layer key, the forger takes these steps:

1. For each of that key's hash chains, keep the lower of the two revealed links.
2. Pick a randomizer with which the forger's message selects that key.
3. Make up the few-time signature and the other four layers.
4. Vary one node until the kept links, hashed forward, can sign the resulting root.

The cost depends on how low the kept links happen to be. Its median is $2^{29}$ hashes, and it lies between $2^{14}$ and $2^{45}$ for 98% of shared keys. If several keys are shared, the forger takes the weakest.

**Demonstration.** For each of 20 test seeds, we waited for a shared key that costs at most $2^{22}$ hashes, which took a median of 33 signatures from each signer. We then forged under both public keys, and the unmodified verifier accepted every forgery. The attack also worked with equal public keys.

**Repair.** A key is made from three 16-byte seeds: `sk_seed` for its one-time and few-time keys, `sk_prf` for its randomizers, and the public seed. conduition hashes a string unique to the pruning into `sk_seed`. That leaves the two signers no one-time key in common, in either mode, and our attack then fails. Hashing it into `sk_prf` alone separates none.

We derive all 48 bytes anew, from the seed and that string, so that the public seeds differ too. With the hash as a random oracle, the two keys then have the distinct public seeds and independent secret seeds that [Appendix G](g-many-keys.md#the-theorem) asks for, until a query names the seed itself. For a seed of 128 bits the chance is $2^{-128}$ a query, which Step 2 there absorbs, so its bound covers both keys. Such a query names no key, so over many wallets the bound gains the term for guessing seed phrases in its [limits](g-many-keys.md#where-the-theorem-stops). A wallet that does not prune can keep the plain seed, but whoever steals its key can then derive the other.

The string must fix which one-time keys every layer keeps, and how the other nodes are filled. A name for the method is not enough if its settings can vary.

## Constant roots

A device that implements one of SHRINCS's two modes can use a fixed constant as the other mode's root in its public key. Signing under a constant root takes about $2^{128}$ hashes, even for the key's owner. A constant stateful root also removes the tree's shape from what a backup must record. [`keys.py`](../scripts/shrincs/keys.py) demonstrates a host-supplied root, a constant one and, with 32-bit roots, the collision below.

The specification is the best place to name the constant, because the host must have no choice in it. A host that may pick a label to hash, for example, can collide that hash with the root of a real tree in about $2^{65}$ work.

The constant should also be nonzero, although zero is the specification's example. A faulty verifier that returned a zeroed root on failure would accept almost any signature under a zero root.

The specification says that a signing key "MUST equal the output of `shrincs_keygen`", and requires a check for this when a key is imported. A constant root and a pruned top layer both need an exception to that rule.

## The coin flip

[`coin_flip.py`](../scripts/shrincs/coin_flip.py) demonstrates the leaks and forgeries below, and evaluates the two bounds.

### Leaks in the stateless mode

A stateless signature reveals ten secrets of a few-time key, which the signer certifies as it signs. Our backdoored device makes each secret an encryption of part of the seed, with the secret's position as the nonce. That hides 160 bytes. The secrets remain pseudorandom and consistent across signatures, so detection takes the seed or the backdoor's key.

The problem is not peculiar to hash-based schemes. FAEST's signatures likewise contain an initialization vector and seeds that the verifier cannot check.

### Leaks in the stateful mode

A stateful signer makes three choices. It picks the randomizer, the *position* of a one-time key in the tree, and a *counter*, which it hashes with the digest to get digits of the right sum. In [Connoravila1's protocol](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/206), the host checks the first two, and that the counter is the least that works. A different valid signature then requires a second preimage, and the [theorem on leaking](#leaking-by-the-device), further on, deals with the rest.

This assumes an honest public key. A device that generated the key unchecked can put the seed in a node of the Merkle path, which is why a second device must regenerate the key.

A new flip also gives a new digest, so every retry must use a new one-time key.

### A flip with no randomness in the device

The device can derive its share safely if the host commits first. Connoravila1 describes this order for elliptic-curve nonces. Below, $\mathit{pk}$ is the public key and $R$ is the randomizer. $H$ and the commitments of the host and of the device are three separate hash functions. Shares and commitments have 256 bits. Stateful positions are numbered in signing order, and the device's state is the first number it may still use.

1. The host sends the mode, the message $m$ with its context string, the position of a stateful signature, and a commitment to a fresh random share $c$.
2. The device derives its share $d$ by a secretly keyed pseudorandom function (PRF), used for nothing else, of an unambiguous encoding of $\mathit{pk}$ and all that the host sent. It sends a commitment to $d$.
3. The host opens $c$, and the device checks it. For a stateful signature, the device refuses if the position is below its state, and otherwise moves its state past the position. It then signs with $R = H(d, c, \mathit{pk}, m)$, and reveals $d$.
4. The host checks $d$ against its commitment, and that the signature is valid with that $R$. For a stateful one, it also checks the position and that the counter is the least.

The state must be checked in step 3. Otherwise a host can open several sessions at one position and then finish them all. With four sessions, our forgery took $2^{16}$ trials. The check and the move are one step, written to rollback-resistant storage before the signature leaves the device, and all stateful signing under the key uses that one state. A host that names the last position forges nothing, but uses up the tree in one session, so the device should also refuse positions far above its state.

A device that flips cannot prune, since $R$ is no longer its to search, as Connoravila1 notes.

### Forging by the host

Take one unpruned key, with oracles and seeds as in [Appendix G](g-many-keys.md). $H$, the commitments and the PRF for $d$ are further random oracles. That PRF's key is `sk_prf` or another 128-bit seed.

**Theorem.** A host makes $q$ classical queries, counting verification's, and opens $n$ sessions, interleaved as it likes, of which at most $s$ stateless ones finish. It outputs a valid message and signature that were not issued with probability at most

$$q(3 \cdot 2^{-128} + \varepsilon) + (q+n)^2/2^{256}, \qquad \varepsilon = 2^{-130} \sum_{r=1}^{10} S(10, r) \mu^r, \qquad \mu = s(1 + q/2^{128})/2^{45},$$

where $S(10, r)$ is the number of partitions of ten things into $r$ parts. The constants are SHRINCS's: $2^{45}$ few-time keys, each with ten trees of $2^{13}$ secrets, of which a signature opens one per tree.

For $s = n = 2^{40}$, the bound reaches 1 just above $q = 2^{126}$, where $\varepsilon = 2^{-129.5}$.

**Step 1: hide the seeds.** Give fresh answers to PRF inputs that use a secret seed, as in Step 2 of Appendix G. This costs $q/2^{128}$. Each new input to the PRF for $d$ now gets a fresh share.

**Step 2: make $R$ fresh.** Stop if one commitment of the host is opened in two ways, if two shares are equal, or if a query contains a share not yet revealed. These have probabilities at most $(q+n)^2/2^{257}$, $n^2/2^{257}$ and $qn/2^{256}$, which sum to at most the last term. Otherwise each finished session repeats an earlier one, signature and all, or has a uniform $R$ drawn after $m$.

**Step 3: remove the targets.** Each stateful position signs at most once, so draw its $R$ and digest in advance. Call public what Appendix G does, without the stateless digests and few-time secrets, and add every leaf and node of the few-time keys. A few-time secret becomes public, and the call on it is kept, when a signature opens it. Hide each position's $(R, m)$ until it is signed, and remove the targets as in Step 3 of Appendix G, but leave the stateless message hash alone. In the new game, a query names a hidden randomizer or input with probability at most $2^{-128}$, and a marked input with probability at most $2^{-128}$, so this costs $q/2^{127}$.

**Step 4: count the covers.** As in Appendix G, a forgery must now be stateless, with a pair $(R^*, m^*)$ that no session used, and ten secrets that sessions opened. Draw in advance a digest for each new input that the host gives the stateless message hash, at most $q$, and one for each stateless session. A session uses its own digest, unless its $(R, m)$ was hashed before. If an earlier session hashed it, nothing new is opened.

For each of the ten trees, take a digest that opened the forgery's secret, and put trees with the same digest in one part. So fix the host's input $(R^*, m^*)$ by its number, a partition of the trees into $r$ parts, a session for each part, and for each session either its own digest or the number of the host's input that it matches. The $r + 1$ digests are distinct draws, so they agree as required with probability $2^{-45r - 130}$. Given all digests and the earlier randomizers, a session's $R$ matches a given input with probability at most $2^{-128}$. Summing over the choices gives $q\varepsilon$. ∎

The factor $1 + q/2^{128}$ allows for randomizers that the host tried before a flip landed on them. Theorem F.1 of [Kudinov's analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972) has a term for the same event.

The theorem also holds for a random $d$ that is drawn afresh in each session, and so is used with one $c$ and one $m$, as in Connoravila1's protocol. Without its last term, it holds for SHRINCS's own randomized signing, whoever chooses the 16 bytes of `opt_rand`: a new PRF input gives a fresh $R$, and a repeated one repeats the signature. All of this is for one key.

**Quantum hosts.** The theorem behind Appendix G's rule also moves the probability itself by at most $2q\sqrt{\lambda}$. Step 1 then costs no more than the first two hops of Kudinov's Theorem 4.1. In Step 2, draw the shares in advance and change the oracles on inputs that contain an unrevealed one. Then $\lambda = n/2^{256}$, which costs $q/2^{107}$ for $n = 2^{40}$. A collision in the host's commitment has probability $O((q+n)^3/2^{256})$, by Theorem 3.1 of [Zhandry](https://arxiv.org/abs/1312.1027), and equal shares are as rare as before. The host now plays Kudinov's Game 2 with randomized signing, unless `opt_rand` repeats there, which has probability at most $s^2/2^{129}$. A repeated session is a replay, and a skipped position is a further request on the same message. The rest of that proof gives existential unforgeability for one key, at the figures of [Appendix H](h-second-preimages.md#what-follows-for-shrincs). Those figures allow $2^{20}$ stateful signatures, skipped positions included, so they cover a tree with up to that many one-time keys, whichever positions the host names.

### Leaking by the device

Now the host is honest, and the device may do anything. It has agreed a strategy and a key with an observer, who sees the public key, may choose the messages, and learns which sessions fail. We assume the following.

- The seed is uniform, and the device chose neither it nor the tree's shape. An honest second device confirmed the public key.
- The host draws a fresh $c$ and names the next position in each session. It publishes only stateful signatures that pass its checks, and keeps the shares and commitments to itself.
- The host runs at most $n$ sessions, one at a time, and stops after $a$ failures. If sessions overlap, those still open when it stops can fail too, and $a$ must include them.
- The device has no other channel, timing included. Its other signatures are channels too: in an ECC leaf or a [hybrid](../05-hybrids.md), each EC nonce needs a flip of its own, which the theorem does not cover.

Let $p$ bound the probability that an observer with $q$ queries forges when the device signs honestly, with uniform randomizers, and a fixed set of sessions fails. For Appendix G's seeds, the proof above without Step 2, at $s = 0$, gives $p \le 3q/2^{128}$.

**Theorem.** With $q$ classical queries in all, counting the host's and verification's, the observer forges with probability at most

$$(p + qn/2^{256}) \sum_{i \le a} \binom{n}{i} + q/2^{128} + (q+n)^2/2^{257}.$$

**Proof.** Stop if two inputs to the device's commitment collide, if a commitment is opened to a value first hashed after it was sent, if anyone but the host hashes a $c$ before it is opened, or if two $c$ are equal. Each query goes to one oracle, so this costs $q^2/2^{257} + qn/2^{256} + n^2/2^{257}$. Otherwise $d$ is fixed before $c$ is known, so we may draw each session's $R$ in advance.

Compare a signature that passes the host's checks with the honest one for the same $R$. Their positions and counters agree, so their digits do, and both verifications call the same tweaks and end at the root. If the signatures differ, follow the calls back from the root to one with the honest output and another input. Each tweak has one honest call, and any other input under it has a fresh output. So this costs $q/2^{128}$, even for a device that knows every secret.

Otherwise, let $F$ be the set of failed sessions. Until the observer hashes some $c$, its view is the one that it has when an honest device fails on the fixed set $F$. In that game it forges with probability at most $p$, and hashes a $c$ with probability at most $qn/2^{256}$. Sum over the sets $F$ of at most $a$ sessions. ∎

The plan is that of [Ateniese, Magri and Venturi](https://eprint.iacr.org/2015/517), whose firewall verifies each signature of a unique or re-randomizable scheme and shuts down at the first that fails. For one signer, their Theorem 7 loses a factor equal to the number of requests, as our sum does for $a = 1$, and their Theorem 6 shows that a firewall must keep state. The flip and the host's checks make a stateful signature unique, up to second preimages.

The sum is a real channel, since skipped positions are public. [Galteland and Gjøsteen](https://eprint.iacr.org/2019/574) credit signaling by halting to Desmedt. One refusal in 100 sessions carries nearly 7 bits, and eight in 1,000 carry 64, which leaves $2^{64}$ guesses at a 12-word seed, or about $2^{32}$ iterations of Grover's algorithm. A host should retire a device after very few failures. Refusals leak the seed, so they add up over all hosts, keys and devices that use it, and the count does not start again with a new one.

The other assumptions are needed too. A device that made the seed has no need to leak it. The share $d$ can be the encrypted seed, or a piece of the seed short enough to find by trial from $c$ or the device's commitment, so none of these may leave the host.

### Forgery from a predictable share

Suppose instead that the host is dishonest, and that $d$ ignores the host's commitment. The host can then forge, while asking for stateless signatures on only one message:

1. Run one session, which reveals $d$.
2. Search offline for about 6,000 values of $c$ that all select one few-time key. There are $2^{45}$ such keys, so each value takes $2^{45}$ trials.
3. Find a randomizer for the host's own message that selects the same key, and needs only secrets that those values of $c$ would reveal.
4. Request the ten signatures that reveal them.

The total is 11 signatures and about $2^{58}$ trials. A host that stores every value of $c$ that it tries, and so aims at all the keys at once, needs only $2^{53}$ trials and as many stored values. We ran both forms with smaller trees.

## Two more checks for wallets

### Compare a signature with an independent one

[onedigitmoney](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64) and [bruno](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/131) suggest that wallets test their SHRINCS keys before relying on them. Such a test should also compare a deterministic signature with one made independently, because one part of the secret key shows nowhere else.

That part is `sk_prf`, from which randomizers are derived. A key whose `sk_prf` has been zeroed has the same addresses, signs validly and passes the specification's import check. But if it signs deterministically, anyone can predict its randomizers. Ten chosen messages and at most about $2^{58}$ trials then yield a forgery, as above ([`zeroed_secret.py`](../scripts/shrincs/zeroed_secret.py)).

### Leave room for an exhausted state

Reusing state is costly, as [Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) showed for Winternitz one-time signatures. In SHRINCS the median forgery takes $2^{39}$ hashes after two messages from one state, and $2^{24}$ after three ([`wots_reuse.py`](../scripts/shrincs/wots_reuse.py)). Switching to the stateless mode does not revoke the reused one-time key.

So the state must be able to record that every key is used, as both the specification and its guide to state management require. Such a record needs space: the guide counts two bits for four signatures, but "exhausted" needs a fifth value.

---

[Contents](../README.md#contents)
