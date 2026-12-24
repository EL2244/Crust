# 1. The output type

The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) adds an output that commits to a Merkle tree of scripts. Each script is a *leaf*, and any one leaf can spend. The form is known as pay-to-Merkle-root (P2MR), from [BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki).

Today's Taproot outputs have such a tree too, but fold its root into a public key, which can spend without any script. As the authors explain, that shortcut does not carry over. Any output in today's format, SegWit, has room for 40 bytes, and a key on the proposal's curve, P-521, takes 66. ([Note 000002](../000002-fast-p521-p384/README.md) has fast constant-time code for this curve.)

## Two kinds of leaf

An *ECC leaf* takes only elliptic-curve (EC) keys, and may be disabled by a later soft fork. A *PQC leaf* (post-quantum) is permanent, and each of its keys includes a key for [SHRINCS](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md), a signature scheme built from SHA-256.

A key with several *parts* is a *hybrid*, written here with "+". Its signature has the same parts, and all of them must verify. Which parts a key has is its *type*. The type is [chosen for each key](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/186), so one script may mix the types that its leaf allows. The proposal does not say how EC keys sign, and we assume Schnorr signatures, as in Taproot.

SHRINCS signs in two modes, under one 48-byte public key. The key holds a 16-byte root for each mode, and either mode can spend.

- A *stateful* signature takes 548 bytes or more. It uses the next of a series of *one-time keys*, so the signer must keep a count, its *state*. Signing two messages from one state lets others forge. These keys sit in a Merkle tree, and a deeper key gives a longer signature. At most two of them sign in 548 bytes.
- A *stateless* signature needs no count, and takes 5,777 bytes.

That is all that Chapters 1 to 10 need of SHRINCS. [Chapter 11](11-shrincs.md) shows how it works.

## Five types of key, and what they weigh

To spend an output, an input supplies a *witness*: one leaf, its Merkle path and the signatures. Fees are paid by weight. A witness byte is one *weight unit* (WU), any other byte is four, and a block holds 4 million.

The smallest signed Taproot input weighs 230 WU. The proposal has five types of key, counting two with today's curve, secp256k1, that were [added in reply to comments](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/65). Here is the lightest input with one key in a two-leaf tree, under the [encodings that we assume](scripts/weights.py). These give P-521 a 132-byte signature, and lift today's [520-byte limit](06-validation.md#making-room-for-large-signatures) on the items that a script handles.

| Leaf | Key type | Weight (WU) | If signed statelessly |
|--|-------|---:|----:|
| ECC | P-521 | 402 | |
| ECC | P-521 + secp256k1 | 499 | |
| PQC | SHRINCS | 802 | 6,031 |
| PQC | SHRINCS + P-521 | 1,001 | 6,230 |
| PQC | SHRINCS + P-521 + secp256k1 | 1,097 | 6,326 |

Each added EC part costs about 100 or 200 WU. What matters far more is whether the SHRINCS signer can keep state.

The authors expect [everyday spends to use an ECC leaf](https://delvingbitcoin.org/t/3288/22), with a PQC leaf held in reserve as a *backup leaf*, though an output may also have [no ECC leaf](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/5). The tree makes a backup cheap to hold. However heavy the backup would be to use, it adds one hash, 32 WU, to a spend that does not use it.

## Why whole leaves are disabled

One could instead allow every kind of key in every script, and later disable the EC signature checks. Pieter Wuille, one of the authors, [shows](https://delvingbitcoin.org/t/3288/1) what goes wrong. A cautious owner writes a script that needs both an EC signature and a SHRINCS one. Disabling then makes the script fail, although it already demands SHRINCS.

With two kinds of leaf, nodes need not guess what a script was meant to do. Disabling removes the ECC leaves and changes nothing else. It does not touch today's output types.

So that nothing permanent rests on EC keys alone, a PQC leaf admits them only inside hybrids. [ajtowns](https://delvingbitcoin.org/t/3288/13) and [SomberNight](https://delvingbitcoin.org/t/3288/15) give policies that this seems to exclude. One of them takes any two of three EC keys, and also a SHRINCS key that the three signers share.

That policy can still be written. Make three hybrids, each with one of the EC keys and all with the same SHRINCS key, and require two of them. If every part signs the same message, as we suggest in [Chapter 5](05-hybrids.md#joining-the-parts), one SHRINCS signature serves for both. But the witness must carry it twice, and signers who share a key must sign statelessly, unless they divide its one-time keys among them. The stateless input weighs about 12,400 WU, where a freely mixed script would take 6,500. Wuille [grants](https://delvingbitcoin.org/t/3288/22) that such mixing, with at least one SHRINCS check, would likely meet the design's aim too, at some cost in complexity.

In fact any mix of P-521 and SHRINCS keys can be written, since a hybrid whose SHRINCS secret is published [acts as a plain EC key](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/204). Such a hybrid can sign statefully, having no secret to lose, and its key can be made so that [no stranger can substitute a larger signature](appendices/b-tripwire.md#details-of-the-opt-out-leaf). Requiring two of three of them, and the shared key just once, brings this policy down to 7,800.

So the split sets what such a policy weighs, and rules none out. Convenient as that is here, it has consequences for the Tripwire of [Chapter 3](03-tripwire.md).

## Terms

Later chapters use these terms without repeating their definitions.

| Term | Meaning |
|--|-------|
| the proposal | The [design by Poinsot and collaborators](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) for a new output type, a Merkle root over leaves |
| ECC leaf | A script with elliptic-curve keys only, for everyday spends, which a later rule may disable |
| PQC leaf | A script in which every key includes a SHRINCS key, and which cannot be disabled |
| backup leaf | A PQC leaf that an owner holds in reserve |
| hybrid | A key with parts from several schemes, all of which must sign |
| stateful and stateless mode | SHRINCS's two ways of signing, with a count of signatures and without, each under its own root in the public key |
| disabling | A consensus change after which ECC leaves can no longer spend |
| the cutoff | The first block in which ECC spends are invalid ([Chapter 3](03-tripwire.md#when-it-takes-effect)) |
| notice | Blocks before the cutoff in which ECC spends already sent can confirm ([Chapter 2](02-disabling.md#spends-in-flight)) |
| the Tripwire | The proposal's rule that disables ECC leaves if a public challenge is solved ([Chapter 3](03-tripwire.md)) |
| the opt-out | A hybrid in a PQC leaf whose SHRINCS secret is published, so that the EC key alone still spends after disabling ([Chapter 3](03-tripwire.md#a-wallet-can-opt-out)) |
| the cover condition | A party that relies on a transaction confirming through an ECC leaf can also complete the same transaction through a PQC leaf, unaided and without giving others a new way to spend ([Chapter 2](02-disabling.md#the-cover-condition)) |

---

[Contents](README.md#contents) · Next: [Disabling without confiscation](02-disabling.md)
