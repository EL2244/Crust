# 12. The security of SHRINCS

The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) says that SHRINCS, its hash-based signature scheme ([Chapter 11](11-shrincs.md)), "is designed so that its security rests only on SHA256", and [rijndael asks](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/16) how well the way that its pieces fit together is understood. Mikhail Kudinov's [analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972) shows that whoever forges a signature on a new message under a given SHRINCS key has broken one of a list of properties of SHA-256. It treats the scheme's different hash functions as independent, and the one that gives stateful digests as a random oracle. It covers the stateful and the stateless mode together, and states the exact loss at every step.

Bitcoin raises a further question. There could be a key for each of the [162 million](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/196) unspent outputs, roughly $2^{27}$ keys, and a thief would be content with any one of them. Is that $2^{27}$ times easier?

It is not. We show this with a short, direct proof that treats the hash functions as random oracles. We then return to Kudinov's analysis, and prove a conjecture on which it relies.

## One guess, one target

Suppose that signatures have revealed a million chain links, and a forger wants to hash backward from any of them. If every chain used the same hash function, the forger could hash one guess and compare the result with all million.

SHRINCS prevents this as SPHINCS+ does, following [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256). Each hash in a chain or tree also takes the key's public seed and a label for its position, called a *tweak*. The forger has to fill in both before hashing, and so has to choose a target first. A guess then has at most about two chances in $2^{128}$, however many keys there are.

The forger's other hope is a lucky digest. A stateless digest names ten secrets of one few-time key, and we call it *covered* if earlier signatures have revealed all ten. Anyone can sign a covered digest, so the forger tries randomizers in search of one.

Covered digests are very rare. Even at a key's limit of $2^{40}$ signatures, they are about one digest in $2^{130}$ ([`many_keys.py`](scripts/bounds/many_keys.py)). The digest also depends on the public seed, so again each try attacks only one key.

## From the idea to a proof

To show that there is no cleverer way, we rig the hash functions so that guesses never succeed. The hashes that check honest signatures still work. Every other input misses its target, even a correct guess at a secret link. No new randomizer or message gives a covered digest.

With these functions, no forgery exists. Take any valid signature and follow its verification backward from the public key. The last hash hit the root, so its inputs were the honest ones, and likewise for each hash before it. No chain is opened earlier than the signer opened it. So no digit is lower than the signer's, and since none can rise unless another falls, each one-time key signs the honest value. At the bottom we reach a message and a signature that the signer issued.

The real functions differ from the rigged ones only at rare inputs that the attacker cannot predict. To forge, it has to come upon one of them. A theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) extends this last step to quantum attackers.

[Appendix G](appendices/g-many-keys.md) has the proof, which is also [proved in Lean](lean/README.md). It bounds the probability of a forgery after $q$ hash queries, counting those that verify it, and the table gives the $q$ at which that bound reaches 1. Classically the bound is $q/2^{127}$, which brute force nearly attains, because a chain link has two preimages on average.

| | Classical | Quantum |
|--------|--:|--:|
| Our bound, for forging under any of $2^{27}$ keys | $2^{127}$ | $2^{61.7}$ |
| Brute force against one key | $2^{127}$ | about $2^{64}$ |

The proof also rules out a new signature on a message that was already signed. This is *strong* unforgeability, and it stops third parties from altering a SHRINCS signature in a transaction.

Bounds over many keys are known for related schemes. [Fluhrer](https://eprint.iacr.org/2017/553) and [Eaton](https://eprint.iacr.org/2017/607) give them for the stateful scheme LMS, and [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) let the attacker steal keys as it goes. [Note 000012](../000012-pq-zcash/notes/signing/stateless-hash-signer.md#6-random-functions) applies the argument above to a stateless signer of its own, and proves that case in Lean, for forgeries on new messages.

## What the proof covers

The signer must use each stateful one-time key at most once and stay within its signature limit. It must also be deterministic, deriving each randomizer from its secret key, its public seed, the message, context string included, and, in the stateful mode, the position of the one-time key. Randomized signing under one key is treated in Kudinov's analysis and, against classical attackers, in [Appendix I](appendices/i-signing-devices.md#forging-by-the-host).

The signer may *prune* its trees, computing only part of each, as Appendix G describes. That leaves fewer few-time keys, so the signature limit must be lower, and the pruning must always be the same. [Chapter 13](13-signing-devices.md) shows what goes wrong when the pruning varies.

Keys must have distinct public seeds and independent, uniform secret seeds. The attacker may then steal any number of keys, and the bound holds for the rest. A key derived from a seed phrase is no stronger than the phrase, and one guess at a phrase can be tested against all wallets that derive their keys alike. With $2^{27}$ wallets and the derivation taken as a random oracle, 24-word phrases leave the table as it is, and 12-word phrases lower our bound to $2^{101}$ and $2^{49.5}$ ([Appendix G](appendices/g-many-keys.md#where-the-theorem-stops)).

## Smaller signatures

Newer kinds of few-time key would make stateless signatures smaller. SHRINCS's authors kept SLH-DSA's in order to reuse its code and analysis and, as [conduition explains](https://delvingbitcoin.org/t/3454/8), because the newer ones lack a thorough quantum proof.

Our proof may help here, because the few-time key enters it only through a count: the fraction of digests that are covered. A design that meets Appendix G's conditions gets its bound from that count. One such design, a custom parameter set from [Chapter 15](15-faest.md), signs in 4,580 bytes instead of 5,777 and gets the same bound as SHRINCS.

There are limits to how far this can go. Note 000012 proves [asymptotic lower bounds](../000012-pq-zcash/notes/signing/plain-signature-floors.md) on the work of verifying a stateless hash-based signature and, for verifiers whose queries are fixed by their input, on its length. It also bounds [in bytes](../000012-pq-zcash/notes/signing/hash-signer-reply-floor.md) what a SPHINCS+-style signing device must send to a host that completes the signature.

## The conjecture in Kudinov's analysis

A random oracle says nothing about which properties a real hash function needs. Kudinov's analysis names them for most uses of SHA-256, and gets its figures by asking how hard each is to break in a random function. For one property, the answer was a conjecture, made by [the designers of SPHINCS+](https://eprint.iacr.org/2019/1086) in 2019.

Take a random function from 128 bits to 128 bits, and call an input *lone* if no other input has the same hash. About 37% of inputs are lone. The property, *decisional second-preimage resistance*, says that an attacker cannot pick one out. The attacker has a list of inputs, each under its own tweak, and may claim that one of them is lone. Its advantage is how much more often it is right than wrong.

[Bernstein and Hülsing](https://eprint.iacr.org/2019/492) bounded this advantage for a single input and a quantum attacker. For a list, their bound is multiplied by the list's length. SHRINCS's list has $2^{61}$ entries, one for each few-time secret. With the conjecture, Kudinov's figures are 121 classical and 58 quantum bits, and a loss that large would cut the second figure to 30 ([`dspr.py`](scripts/bounds/dspr.py)). The conjecture is that the length does not matter.

To see why it holds, take a lone input and secretly change the function at a random place, so that a second input collides with it. An attacker who does not notice will make the same claim as before, and will now be wrong. Noticing takes a search under that input's tweak. But queries spent on one tweak are no help with another, so a longer list only spreads the same queries more thinly.

[Appendix H](appendices/h-second-preimages.md) proves that, however long the list, $q$ quantum queries give an advantage of at most $32q^2/2^{128}$. Classical queries give at most $(q+1)/2^{128}$, and nothing while $q$ is below $2^{126}$. This theorem too is proved in Lean. It implies the bounds that Kudinov uses, and applies to SLH-DSA as well.

Kudinov makes two other conjectures, both about SHA-256 itself, and proves a form of each for random functions (Lemmas 3.2 and 4.1). With independent random functions, SHRINCS thus has two proofs that need no conjecture. Kudinov's [then gives](appendices/h-second-preimages.md#what-follows-for-shrincs) 120 and 56 bits, and says what to ask of most uses of SHA-256. Ours covers many keys and strong unforgeability.

---

[Contents](README.md#contents) · Next: [Three pitfalls for signing devices](13-signing-devices.md)
