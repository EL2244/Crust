# Appendix G. Strong unforgeability over many keys

This appendix proves the bound of [Chapter 12](../12-security.md), for a family of schemes that includes SHRINCS, pruned SHRINCS and some smaller designs. We describe the family, state and prove the theorem, and then evaluate it. The theorem also has a [Lean proof](../lean/README.md), for classical and quantum queries and with SHRINCS as a member of the family.

Starting from Katz's random-oracle proof for the stateful scheme LMS, [Fluhrer](https://eprint.iacr.org/2017/553) bounds classical multi-key attacks on it, and [Eaton](https://eprint.iacr.org/2017/607) quantum ones. Eaton's proof, like our step 3, comes down to finding a marked input, and gives $580q/2^{n/2}$ for $n$-bit hashes. [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) study tight classical security of hash-based signatures under adaptive corruptions, from collision resistance.

Against classical attackers, [Kudinov, Wagner and Wambsgans](https://eprint.iacr.org/2026/2626) prove random-oracle bounds in Lean, among them 127 bits of strong unforgeability for SLH-DSA-128s, and entries to a contest for smaller designs (the SHRINCS+ challenge), such as [Faycal's](https://delvingbitcoin.org/t/3454/1), come with machine-checked ones. [Note 000012](../../000012-pq-zcash/notes/signing/stateless-hash-signer.md#6-random-functions) applies the argument in this appendix to a stateless signer in the manner of SPHINCS+C, and proves that case in Lean, for forgeries on new messages.

## The schemes

A key has SHRINCS's stateful mode, with any tree that its verifier can address, or with a constant in place of the root. Its stateless mode differs from SHRINCS's only in the number and heights of the layers, the one-time keys' chains and digits, the few-time scheme and the choice of randomizer.

*Pruning* replaces subtrees of the layers by constants or by outputs of a pseudorandom function (PRF), and leaves the verifier unchanged. A constant stateless root is the case in which the whole top layer is pruned. All these choices, constants included, are fixed before the oracles and secret seeds are drawn.

A one-time key may use a checksum, as in SHRINCS's stateless mode, or a fixed digit sum, as in its stateful mode. The second kind is [WOTS+C](https://eprint.iacr.org/2022/778). Its signer hashes the signed value with a counter, tries counters until the hash's digits have the right sum, and puts the counter in the signature.

We require five conditions of both modes. They speak of a one-time key signing a root. In the stateful mode it signs a digest instead. Each one-time or few-time key also has a root of its own, one hash that stands for the key.

**Condition 1: each query names a key.** The hash functions and PRFs are independent random oracles, as in Assumption 4.1 of [Kudinov's analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972). Every call takes the key's public seed, as in the specification's deterministic variant. All of a key's calls to one PRF use the same secret seed.

**Condition 2: each tweak names a position.** Each value in a key has 128 bits and a position of its own. It is a constant, its own PRF output, or a hash of a fixed sequence of earlier values under a fixed tweak. A tweak fixes the position of the output and of each input, for signer and verifier alike, pruned or not.

No value in a one-time or few-time key depends on a value outside it, and only its root is used elsewhere.

**Condition 3: hashing forward cannot change what a one-time key signs.** Each one-time key is one leaf of one tree, and signs the one root below it. It has one chain per digit, no two sharing a link, and its own root is the hash of their ends. Each chain starts from a PRF output, and digit $d$ opens the link $d$ steps on. The digits are found in one of two ways:

- They are a fixed function of the signed root, and the verifier accepts every root.
- In WOTS+C, they are a fixed function of the 128-bit hash of that root with the signature's counter, under a tweak used for nothing else. The verifier accepts a fixed set of hashes. The signer takes the least counter whose hash is accepted, and fails if there is none.

Of any two roots or hashes that the verifier accepts, each has the lower digit in some place.

**Condition 4: the digest comes from a secret randomizer.** Each mode has its own message hash and its own PRF for randomizers. Both take the message $m$, context string included, and may also take the key's roots. A randomizer $R$ has a fixed length of at least 128 bits. We write the digest as $H(R, m)$, with the public key filled in.

In the stateless mode, a digest alone determines whether the verifier allows it, which few-time key it selects, and which of that key's values to open. (SHRINCS allows every digest. A smaller design may allow only those that give short signatures.) A digest is *usable* if it is allowed and its few-time key is not pruned. The signer tries randomizers until the digest is usable, and the PRF also takes the number of the try, $0, 1, \dots$. If every digest is usable, one try is enough and the number may be omitted.

In the stateful mode there is one try. The message hash and the PRF both take the position of the one-time key, and the digest has at least 128 bits.

**Condition 5: the verifier uses all of the signature.** A signature is the only accepted encoding of $R$, one link per digit, the Merkle paths, and any opened few-time values, WOTS+C counters and stateful position.

The verifier puts each link, node and few-time value at the one position that the digest, digits and stateful position give it. It then computes one root for the few-time key and one for each tree of one-time keys, and every such value feeds into one of these roots. It does so by the hashes of condition 2 alone. Since it does not know how the key was built, it proceeds as if nothing were pruned and any stateful position were a leaf of the tree.

### The conditions for SHRINCS

SHRINCS meets all five. We follow [`shrincs.py`](../scripts/shrincs/shrincs.py), with deterministic signing. It is our own implementation of the specification. Scripts that also run on the reference code give the same output there.

1. The chain, tree, root, PRF and counter hashes are SHA-256 of the public seed, 48 zero bytes, a 22-byte tweak called an *address* (its first ten bytes, for the counter hash) and the input. The address's type byte tells them apart: 0 to 4 and 16 to 18 for hashes at positions, 5, 6 and 21 for the PRF, and 22 for the counter hash. The message hashes begin with $R$ and the public seed. The randomizers are HMAC under the second secret seed, padded differently in the two modes, with the public seed first in the message.
2. An address holds a layer or height, a 64-bit tree or node index, the type and three words, and these fix the position. A stateful position is a depth $\delta$ and an index $i$. The verifier takes any with $1 \le \delta \le 255$ and $i < 2^{\min(\delta, 64)}$, and climbs from $(\delta, i)$ to $(\delta - 1, \lfloor i/2 \rfloor)$, so every path ends at the root. The stateful tree may be any tree on these positions. Each of them has two tweaks, one as a leaf and one as a node.
3. A stateless one-time key signs the 32 four-bit digits of a root, and three more that encode 480 minus their sum. Raising digits of the root lowers the checksum, and so lowers one of its digits. A stateful one signs the 32 digits of the counter hash, which must add up to 240. Its search over $2^{16}$ counters fails with probability below $2^{-1450}$.
4. Every digest is usable. Each mode puts the other's root in front of the message, and its message hash also takes its own. Randomizers have 128 bits and digests 256. Our [pruned signer](../scripts/shrincs/pruning.py) adds an 8-byte try number to the PRF's message.
5. The first byte gives the mode and depth, which fix every length, and the range check leaves one encoding of the index. The context's length is encoded, so a context and message are read in one way.

[`many_keys.py`](../scripts/bounds/many_keys.py) traces items 1, 2, 4 and 5 on the unpruned signer and the verifier, for a key cut down to 64 few-time keys, and notices ten faulty variants. It also changes bits and lengths of valid signatures, and the verifier rejects every change. The trace of hash calls and the faulty variants run on `shrincs.py` alone. The changed-signature test runs on either implementation.

## The theorem

There are any number of keys. They have fixed, distinct public seeds and independent, uniform 128-bit secret seeds. (Among $2^{27}$ random public seeds, two collide with probability $2^{-75}$.)

Each key answers classical requests for signatures. It answers stateless ones up to its signature limit, and uses each stateful one-time key at most once, in any order. A failed request counts toward the limit, or uses up its one-time key. A key with no usable digest has limit 0. The attacker may also demand any key's secret seeds. It wins with a valid combination of key, message and signature that was not issued, under a key whose seeds it has not demanded.

The bound depends mainly on $\varepsilon$, which measures how many digests are covered under the unluckiest key. For each key, draw as many uniform usable digests as its limit. A usable digest is *covered* if all the few-time values that it opens, authentication nodes included, follow by the hashes of condition 2 from the constants, the few-time roots and what the drawn digests open.

To each key's covered fraction of all digests add $2^{-\rho}$, where $\rho$ is the length of its stateless randomizer. Take the largest sum among the keys, or $2^{-127}$ if that is larger, and let $\varepsilon$ be its mean over the draws. Let $\sigma$ be the largest $2^{-\rho}$ among keys that have both usable and unusable digests, or 0 if there are none.

**Theorem.** With $q$ classical queries, the attacker wins with probability at most $q(\sigma + \varepsilon)$. With $q$ quantum queries, the bound is $4q^2(\sqrt{\sigma} + 2^{-64} + \sqrt{\varepsilon})^2$. The count includes the calls that verify the forgery, but not those that generate keys and sign. If signers can abandon the search for $R$, add the probability that any does.

## The proof

We change the oracles three times. The first two changes fix everything that the signers will reveal before the attacker starts. The third rigs the oracles so that no guess succeeds.

One rule prices a change. Suppose that, in either the old or the new game, each query, if measured, would hit a changed input with probability at most $\lambda$. Then the probability of winning moves by at most $q\lambda$. With quantum queries, its square root moves by at most $2q\sqrt{\lambda}$, by Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

That theorem allows auxiliary input correlated with the oracles, so the signers read their unchanged values from it. Our oracles will also vary as the game goes on, which we model by a fixed oracle that also takes the list of requests and demands so far.

Each query concerns one key, named by its public seed. Once a key's seeds are demanded, its queries get their unchanged answers in every game. What we hide for one key is independent of everything under other public seeds, so demands affect no $\lambda$.

### Step 1: remove the search

Let the signers search without limit, which changes nothing unless one would have abandoned. A searching signer's randomizer depends on the message hash. After a small change to that hash, it is distributed as a uniform randomizer at which a usable digest has been planted.

For each key with usable digests and each message, pick a fresh uniform $R'$. If $H(R', m)$ is unusable, replace it with a uniform usable digest. The old game does not depend on $R'$, so $\lambda = \sigma$.

The signer keeps the $R$ that it found with the unchanged hash. Where its search would never end, and the attacker would wait for ever, it now takes $R'$.

The table $H(\cdot, m)$ is uniform but for a uniform usable digest planted at $R'$. Given that table, $R$ and $R'$ are each uniform among its usable entries, by symmetry. So we may treat $R$ as the planted point, once the next step hides the rejected randomizers.

### Step 2: hide the seeds and digests

Give fresh uniform answers to PRF inputs that use the key's secret seeds. In both modes, do the same for each signer's $(R, m)$, until that signature is requested.

Signing is deterministic, so a query's other arguments, the stateful position among them, fix the one seed or randomizer that it must guess. The roots come from other oracles. In the new game, the value to guess is independent of the attacker's view, so $\lambda = 2^{-128}$.

The digest at a signer's $(R, m)$ is now unseen until it is requested or the key's seeds are demanded. It is uniform, among usable digests in the stateless mode, and independent of the rest. So we may draw in advance the digests for requests made before a demand: the stateless ones in order of use, and one for each stateful one-time key. Every one-time key then has a fixed message. Call these values *public*:

- the digests, WOTS+C counter searches, constants, few-time roots, and nodes of the trees of one-time keys;
- the signatures on those roots and digests (none, where a counter search fails);
- repeatedly, the output of any honest call whose inputs are all public.

Until a demand, signatures contain only public values and randomizers. Each value has its own tweak or PRF input, so the other values are uniform and independent of the public ones.

### Step 3: remove the targets

An input's *targets* are the outputs that would help a forger:

| Input to | Targets |
|---|---|
| The hash at any position (whether presented as leaf or node) | The value there, if public |
| A one-time key's counter hash, or a stateful one-time key's message hash | The output that the signer uses |
| The stateless message hash | All covered digests |

Keep the honest calls on public values and requested messages, and answer every other input uniformly among its non-targets.

To find $\lambda$, we recover the old game from this one. Mark each of those other inputs independently to return a uniform target, with probability equal to its fraction of targets. Then restore the remaining honest calls of condition 2, of which each tweak has at most one.

Given the public values, the marks and those calls' inputs are independent of the new game. A query to the stateless message hash hits them with probability at most its key's covered fraction, and any other query with probability at most $2^{-128} + 2^{-128}$. So $\lambda \le \varepsilon$.

### No forgery exists

Follow an accepting verification back from the root. Each call returns a target, so it is a kept call, and its inputs are public. A pruned node, a constant root or a one-time key whose counter search failed has no such call, and neither has a leaf presented as a node or a node as a leaf. The verification passes through none of these.

Only public links are opened, so no digit is below the honest one. By condition 3 the digits encode the honest root or, in WOTS+C, the honest counter hash. That hash is a target, so its inputs, the counter and the signed value, are honest too.

At the bottom, the digest is covered or is the stateful one-time key's. It is a target, so $(R, m)$ is that of a request. No counter search on this path failed, so the signature was issued, and by condition 5 the two signatures are equal.

### Adding the losses

The quantum bound follows by adding the three square roots.

Classically, steps 2 and 3 are charged together. Call a query *bad* if it hits an input that either step changes. Each step leaves the game as it was until a query hits one of that step's inputs, and drawing the digests in advance changes no probability. So the probability of winning after step 1 is at most that of a win or a bad query in the last game, where there is no win.

In the last game, given the public values, the seeds, hidden randomizers, marks and remaining honest inputs are independent of the attacker's view. Each query goes to one oracle. It is bad with probability at most $2^{-128}$ for a PRF, $2^{-\rho}$ plus the key's covered fraction for the stateless message hash, and $2^{-128} + 2^{-128}$ for any other hash. The two steps together therefore cost $q\varepsilon$. ∎

[`many_keys.py`](../scripts/bounds/many_keys.py) checks step 1 exactly on small tables, and searches the last game exhaustively for tiny keys in both modes. Leaving out any kind of target gives forgeries.

## The figures

[`many_keys.py`](../scripts/bounds/many_keys.py) bounds $\varepsilon$ as follows. A few-time key that is drawn $n$ times covers at most a fraction $c(n)$ of all digests. With $2^h$ few-time keys before pruning, $c(n)$ is $n^k/2^{ka+h}$ for $k$ groups of $2^a$ secrets, as in SHRINCS, and $\binom{kn}{k}/\big(2^h\binom{t}{k}\big)$ for any $k$ of $t$ secrets, as in the *custom sets*, our smaller parameter sets of [Appendix J](j-measurements.md).

Let $n_i$ count the draws of few-time key $i$, and fix a cap $N$. A key's covered fraction is at most $A + B$, where $A = \sum_i c(\min(n_i, N))$ and $B = \sum_i c(n_i) - A$. For $U$ keys of one scheme, with covered fractions $C_1, \dots, C_U$, any $\varphi \ge 0$ and any integer $p \ge 1$, Jensen's inequality gives

$$\mathbb{E}[\max(\varphi, C_1, \dots, C_U)] \le \big(\varphi^p + U\,\mathbb{E}[A^p]\big)^{1/p} + U\,\mathbb{E}[B].$$

The counts are multinomial, and so [negatively associated](https://doi.org/10.1214/aos/1176346079). Hence $\mathbb{E}[A^p]$ is at most its value for independent counts. That is at most the $p$-th moment of the distribution whose $j$-th cumulant is $\sum_i \mathbb{E}[c(\min(n_i, N))^j]$. The script takes $\varphi = 2^{-127} - 2^{-\rho}$ and the best $N < 40$ and $p \le 40$, and adds $2^{-\rho}$.

The table gives $\log_2 q$ where the theorem's bound reaches 1, for $2^{27}$ keys that each sign up to their limit. The last three rows are the smaller parameter sets of [Appendix J](j-measurements.md). The custom sets have 256-bit randomizers, and the others 128-bit ones.

| Scheme | Signature limit | Classical | Quantum |
|--------|---:|--:|--:|
| SHRINCS | $2^{40}$ | 127.0 | 61.7 |
| SHRINCS, pruned to one few-time key in $2^{13}$ | $2^{31}$ | 126.4 | 61.2 |
| Custom, 4,580 bytes | $2^{40}$ | 127.0 | 61.7 |
| SLH-DSA's algorithms, 4,144 bytes | $2^{20}$ | 126.8 | 61.7 |
| Custom, 3,100 bytes | $2^{20}$ | 122.9 | 60.2 |

Deterministic SLH-DSA-128s with $2^{64}$ signatures also gets 127.0, the figure that Kudinov, Wagner and Wambsgans prove tight.

**Generic search.** For SHRINCS, it comes within a tenth of a bit of the classical bound. A revealed chain link has two preimages on average, the signer's own and a chance one, so $q$ guesses find one with probability about $q/2^{127}$ while $q$ is small against $2^{128}$. One preimage is enough. Given a stateless signature, the forger picks a message and randomizer whose digest selects the same top-layer one-time key, and fills the rest of the signature below that key with arbitrary bytes. It varies the last authentication node there until the root has the signed digits, but for one lowered by 1 and another raised by 1, which keeps the checksum. This takes about $2^{118}$ hashes, and leaves one link to invert. With $2^{123}$ queries in all, the forger succeeds with 94% of the bound's probability. Grover's algorithm finds the root in about $2^{59}$ iterations and inverts the link in about $2^{63}$, each of two queries, so the quantum bound is about two bits below this search.

**The unluckiest key.** It can be far from the mean, most of all when few-time keys are few. For the 4,144-byte set, the mean covered fraction is $2^{-134.0}$. The largest among $2^{27}$ keys has a mean between $2^{-127.9}$ and $2^{-127.6}$, and among $2^{40}$ keys between $2^{-124.9}$ and $2^{-124.7}$. The lower figures count only the most used few-time key. An attacker who sees the signatures can pick that key, so a signature limit should be checked against the unluckiest of many keys. For a single key, the last two rows give 127.0 and 61.7.

The last row is probably loose by several bits, since $c(n)$ also counts digests that the verifier disallows for needing too many authentication nodes. In samples of few-time keys used 7 to 10 times, the verifier allowed about 1 in $2^8$ to 1 in $2^9$ of them. That is an estimate for typical keys, not a bound.

## Where the theorem stops

Condition 4 is the one to watch in a new design. [Abri and Katz's](https://eprint.iacr.org/2025/2069) few-time scheme PORS+FP sends a counter beside $R$, and so falls outside it. Our custom sets use PORS+FP but search for $R$ itself.

Condition 1 requires the public seed in each call that derives $R$. A pruned signer breaks this if it passes a bare try number as the specification's optional randomness, `opt_rand`, where the public seed would go. Ours keeps the public seed there, and adds the number to the PRF's message.

The stateful half of condition 4 is needed too. If the randomizer could be predicted, anyone could search for two messages whose counter hashes agree, request a signature on one and forge the other, in about $2^{67}$ trials.

The theorem takes secret seeds to be uniform and independent. Suppose instead that $W$ wallets have uniform phrases of $\kappa$ bits, and that a further random oracle derives each key's seeds from its wallet's phrase and a label that is unique within the wallet. Give fresh answers to that oracle's inputs that hold a phrase, until the phrase is demanded, which counts as a demand for all its keys. Then $\lambda = W/2^\kappa$, which adds $qW/2^\kappa$ to the classical bound and $\sqrt{W/2^\kappa}$ to the sum in the quantum one. Both bounds also gain $W^2/2^{\kappa+1}$, for two equal phrases. For 24-word phrases, $\kappa = 256$ and no figure changes. For 12 words, $\kappa = 128$, and with $2^{27}$ wallets SHRINCS's figures fall to 101.0 and 49.5 ([`many_keys.py`](../scripts/bounds/many_keys.py)). The loss is real when wallets share their labels: one of $W$ wallets falls in $2^{128}/W$ guesses.

The theorem does not restrain a key's owner, who can search for a collision that makes one signature fit two messages ([`two_messages.py`](../scripts/shrincs/two_messages.py)). For a stateful signature, the owner looks for two messages that give the same digits, in about $2^{67}$ trials. For a stateless one, the owner fills all but the top layer with arbitrary bytes, and looks for two messages that give one top-layer key the same root, in about $2^{68}$ trials, each most of a verification. These counts are classical. Generic quantum collision search takes about the cube root of the space searched in place of the square root, given that much memory readable in superposition. None of this helps a forger, but a script must not infer that two messages are equal because one signature verifies on both.

Condition 1 treats SHRINCS's uses of SHA-256 as separate oracles. Their inputs differ in the type byte, in bytes 16 to 47 or in length, unless the public seed repeats one of the five bytes `00`, `36`, `5c`, `a3` and `c9`, the two roots are equal, or the inner hash of a digest matches 192 bits that the public key fixes. The first two have a chance of order $2^{-128}$ per random key. Lemma 4.3 of Kudinov's analysis makes the same check.

Each message hash and each HMAC is one SHA-256 call inside another, and condition 1 also assumes that the pair acts as one random function. Under one $R$ or key, two messages with the same inner hash share an output, and $q$ queries find such a pair with probability of order $q^2/2^{256}$, or $q^3/2^{256}$ if they are quantum. The custom sets' rows assume the same of their [message hash](../scripts/frontier/hashsig.cpp), which expands a 256-bit hash by calls that omit the public seed.

SHA-256's internal structure is outside both this model and Kudinov's figures. [Perlner, Kelsey and Cooper](https://eprint.iacr.org/2022/1061) used it in multi-target attacks that weakened an earlier SPHINCS+ at NIST's highest security category. Those attacks need a match on the full 256-bit state. The signers' own calls are targets too, about $T = 2^{85}$ distinct ones if $2^{27}$ keys sign up to their stateless limit. Heuristically, $q$ classical calls find a match with probability of order $q(q + T)/2^{256}$, which is below $q/2^{128}$, and $q$ quantum calls with probability of order $q^2(q + T)/2^{256}$, which is below $q^2/2^{128}$.

Theorem 25 of [note 000012](../../000012-pq-zcash/notes/quantum-proofs/sponge-quantum-indifferentiability.md) shows that a Merkle–Damgård chain over a random compression function passes for a random oracle when queries are quantum. The theorem needs prefix-free inputs, and SHA-256 padding does not by itself make inputs prefix-free. It does not reach the block cipher inside the compression function. And its bound for $s$ calls, $22s^{3/2}/2^{128}$ for a 256-bit state, counts the signers' calls among them, and reaches 1 near $s = 2^{82}$, which is below $T$. For LMS with an untruncated hash, Fluhrer's classical proof takes the compression function itself as the random oracle.

---

[Contents](../README.md#contents)
