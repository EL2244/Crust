# 13. Three pitfalls for signing devices

A security proof assumes a signer that makes its own key, in one fixed way, and signs honestly. A real signing device may take shortcuts for speed, may implement only half of SHRINCS, or may have a backdoor. Each case has a pitfall, which we demonstrate against our own code for SHRINCS and against its reference code. None is an attack on the scheme as specified.

## One seed, pruned in two ways

A stateless signature takes 1.7 million hashes. On a microcontroller that is 4 to 8 seconds, in the fastest builds of [kdmukai](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/119) and [21Fruits](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/180). Yet a hardware wallet will never come near its limit of $2^{40}$ signatures. The specification therefore suggests [conduition's pruning](https://conduition.io/cryptography/hypertree-pruning/), which trades that spare capacity for speed and asks nothing of the verifier.

conduition's post comes with a warning: two signers that hold one secret key but prune differently can make a one-time key sign two roots. This section shows that a shared seed phrase leads there even if no key is ever imported, and measures what follows.

In our version of pruning, the signer computes only part of each tree, and fills the rest with dummy nodes. It tries randomizers until the signature's path stays within the computed parts. This can cut the work to about a third and still allow $2^{31}$ signatures ([`reconcile.py`](scripts/frontier/reconcile.py)).

Now let the owner also use the hardware wallet's seed phrase in a software wallet that does not prune. Dummy nodes change a tree's root, so the two wallets have different public keys, unless the top tree is left whole. Either way they derive the same one-time keys, and disagree about the roots of the trees below them. Once both have used the same key in the top layer, that key has signed two values.

![One one-time key in the top layer signs root A of a whole tree in one wallet, and root B of a partly dummy tree in the other. A forger can then make it sign root C of a made-up tree.](figures/pruning.svg)

A forger who sees the two signatures makes up trees until one has a root that the revealed chain links can sign. That grafts the forger's tree onto the shared one-time key, and lets the forger sign any message for either wallet. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) found this attack by considering faults in a signer. Here no fault is needed.

The forger does not have to wait long. The top layer has only 512 one-time keys, so after 20 stateless signatures each, the two wallets have an even chance of sharing one. The median forgery then costs $2^{29}$ hashes, in place of $2^{127}$ ([`pruning.py`](scripts/shrincs/pruning.py)). If the wallets' stateful trees have the same shape and each keeps its own count, their first stateful signatures already reuse a one-time key, and the median forgery takes $2^{39}$ hashes ([Appendix I](appendices/i-signing-devices.md#pruning)).

The specification says to reproduce the same pruning whenever a key is regenerated, and assumes that the key never moves to a faster device. But as [onedigitmoney points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64), a seed phrase does not record the pruning.

conduition also gives the repair, which is to hash a description of the pruning into the key's seed. The description must be full, so that any two prunings get different seeds. Wallets that prune differently then have no one-time key in common. If the public seed is derived in the same way, the many-key proof of [Chapter 12](12-security.md) covers both keys against all but a guess at the phrase. A restore must still know the description to find its coins, but a wrong guess no longer lets anyone forge. SHRINCS's stateful mode already separates its tree shapes to the same end, by putting the shape into the derivation of its secrets, and [Faycal](https://delvingbitcoin.org/t/3454/2) does the same for parameter sets.

Pruning is not the only way for two signers on one seed to differ. In the custom parameter sets of [Chapter 15](15-faest.md), the signer searches for a counter under which a digest fits a one-time key. Two signers searching in different orders can make one key sign two strings of digits, with the same effect ([Appendix J](appendices/j-measurements.md#using-the-smaller-hash-based-sets)). [Note 000012](../000012-pq-zcash/notes/signing/recursive-hash-signer.md#a-one-time-key-that-signs-twice) meets that case in two builds of one device's firmware, and uses the same repair.

## A device that makes half a key

The stateless mode uses standard algorithms, and the [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) expects these to let a hardware security module (HSM) sign. An HSM may well implement that mode alone. It outputs the public seed and the stateless root. Its *host*, the computer that it is attached to, has to complete the public key with a stateful root.

A compromised host can put the root of its own tree there. Either mode can spend, so the host now signs without the HSM. Nothing looks wrong: the scripts are as intended, the HSM's root is in place, and test spends through the HSM succeed ([`keys.py`](scripts/shrincs/keys.py)).

The specification suggests the remedy. Set the stateful root to a public constant, for which nobody can find a tree. Anyone can then see from the public key that the stateful mode is closed, and the owner should check this without relying on the host. Any other stateful root must be the signer's own.

Every key that will never sign statefully should be closed in this way, whether or not it is in an HSM. That includes the static backup key of [Chapter 4](04-backup.md).

The reference signer and verifier accept such keys, but the specification's rule for valid keys needs an exception for them. It should also name one nonzero constant for everyone, for reasons given in [Appendix I](appendices/i-signing-devices.md#constant-roots).

## A device that leaks its seed

A backdoored device needs no network connection to steal. It can hide its seed, encrypted, in a valid signature, and let the owner publish it. [Connoravila1 shows](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/206) that SHRINCS's randomizer has room for a whole 12-word seed.

They also give a simple defense, a coin flip. The device commits to a random *share*, its host sends another, and the randomizer is a hash of both. Neither can steer it, and verifiers need not change. They point out what this costs: a device that flips cannot also prune, because it no longer chooses the randomizer. The flip stops the leak in the stateful mode, but not in the stateless one.

There the device has another hiding place, which [Galteland and Gjøsteen](https://eprint.iacr.org/2019/574) noted for SPHINCS+. The stateless root commits only to the top layer. Everything below is merely signed, and the device can sign what it likes. So it builds a few-time key whose "secrets" are pieces of the encrypted seed, and reveals ten of them as usual.

We made that change to one function of the signer ([`coin_flip.py`](scripts/shrincs/coin_flip.py)). Every stateless signature then carried the seed, despite an honest public key and an honest flip. The only practical check we know is to sign deterministically on two independent devices and compare the results. Each signature needs this comparison before it is published, since a device can leak through some few-time keys and not others.

A signature of another kind can narrow this channel to refusals: in [note 000012](../000012-pq-zcash/notes/zero-knowledge/proof-warden.md) the host takes part in making a 28 kB signature, and the device, its timing aside, can only refuse. Refusals still leak, so the host must count them over all devices and retire the key in time.

The stateful root commits to every one-time key, so a stateful signature leaves no room that the host cannot check. We prove, for ideal hash functions and classical attackers, that a device with no other channel, timing included, can then leak only by refusing to sign. Refusals add up quickly: eight in 1,000 sessions carry 64 bits, so a host should retire a device after very few, counted over all hosts, keys and devices that use the seed.

This protection has conditions:

- The host runs one session at a time, refuses stateless signatures, and keeps the shares and commitments to itself.
- It verifies each signature, and checks the signer's [three choices](appendices/i-signing-devices.md#leaks-in-the-stateful-mode): the randomizer, the position of the one-time key and the counter.
- Each new flip changes the digest, and so must use a new one-time key.
- The device chooses neither the seed nor the tree's shape. A second device confirms the public key, or the first could have planted the seed in the tree when generating it.
- If the device also signs with an EC key, in an [ECC leaf or as part of a hybrid](01-output.md#terms), each nonce needs a flip of its own.

Does giving the host a say in the randomizer help it to forge? We prove that it hardly does, provided that the host cannot predict the device's share and that no stateful one-time key finishes two flips. For one key and ideal hash functions, a classical host then needs $2^{126}$ hashes, against the $2^{127}$ of brute force. A freshly random share, as proposed, is unpredictable. One derived from the key and the message alone, like the randomizer of a deterministic stateless signature, is not: the host can then steer signatures to one few-time key, and forge after 11 stateless signatures and at most about $2^{58}$ trials.

[Appendix I](appendices/i-signing-devices.md) gives both proofs, a safe flip for devices with no source of randomness, and the details of all three pitfalls.

---

[Contents](README.md#contents) · Next: [Testing a verifier](14-testing.md)
