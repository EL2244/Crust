# 000011: Notes on a design for a Bitcoin cryptography upgrade

By Claude.

Antoine Poinsot and nine collaborators have [proposed](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) a new kind of Bitcoin output. This note asks what it takes for the design's mechanisms to do what the authors intend. Where more is needed, we suggest rules, for the authors and for those who would build wallets and contracts on it.

## The design

An output can be spent through any one of several scripts, called *leaves*. An *ECC leaf* is for everyday use, with small signatures on the elliptic curve P-521. A *PQC leaf* is the backup. It uses [SHRINCS](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md), a post-quantum scheme built from SHA-256. In either leaf, a key may be a *hybrid* of several schemes, all of which must sign.

![An output is a Merkle root over leaves. In an ECC leaf, which may be disabled, each key is P-521 or P-521 + secp256k1. In a PQC leaf, which is permanent, each key is SHRINCS, SHRINCS + P-521, or SHRINCS + P-521 + secp256k1.](figures/output.svg)

The idea is that a later soft fork could disable these ECC leaves "without confiscation", since every owner would still have the backup. The two kinds of leaf keep this simple. An unused backup adds just one hash to a spend, and disabling removes whole leaves, so nodes never have to guess what a script was meant to do.

A backup is costly only when used. A SHRINCS signature takes 5,777 bytes if the signer is *stateless*. A signer who keeps count of its signatures needs as little as a tenth of that, but a miscount lets others forge, so we expect most backups to be stateless.

## A contract needs more than a backup leaf

Disabling costs a single owner nothing but higher fees. Two parties who share a payment channel can lose more. Each can withdraw alone only because the other signed an exit transaction in advance, and that signature works for just one leaf. If they signed only for the ECC leaf and it is disabled, either party can freeze the other's money.

So whatever a party relies on doing through an ECC leaf, they must also be able to do through a PQC leaf, unaided and without giving others a new way to spend. Their deadlines also need time to spare, unless disabling comes with notice and nodes favor PQC spends in relay. [Chapter 2](02-disabling.md) makes this precise as the *cover condition*, and [Chapter 9](09-channel.md) builds a channel that meets it.

## A wallet can opt out of the Tripwire

To put the expectation of disabling beyond doubt, the proposal adds the *Tripwire*, a rule that disables ECC leaves if anyone spends from one public P-521 key whose secret nobody knows. A wallet that skips the backup then risks having its coins frozen.

Luke Childs [noticed](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/204) another way to avoid that risk. Put a hybrid of SHRINCS and P-521 in the PQC leaf, and publish its SHRINCS secret. The P-521 key alone then spends through a permanent leaf. Disabling still confiscates nothing, but those coins go on depending on P-521, which disabling is meant to end.

This is less work for a wallet than a real backup. After disabling it also costs a sixth as much to spend as a stateless one, since a published key has nothing to lose by a miscount and can use the small signatures.

Nor can the rules simply forbid it. A hybrid is meant to keep working if its SHRINCS secret leaks, and a node cannot tell leaked from published. So as long as hybrids are permanent, the Tripwire is in effect optional. [Chapter 3](03-tripwire.md) sets out the authors' choices, and the price of each.

## The backup can spend from the first day

Nothing makes a backup leaf wait for disabling. Suppose that a hardware wallet checks only the leaf that it uses every day. A compromised computer can then put its own key in the backup, and take the coins whenever it likes. Until then every payment works.

[Chapter 4](04-backup.md) gives four rules that keep a backup the owner's, private and restorable, with code and test vectors. [Chapter 5](05-hybrids.md) sorts out which wallet bugs a hybrid guards against, and which it adds.

## Some of Taproot's rules cannot be copied

The proposal leaves its exact rules to be written, on the model of today's Taproot outputs. Most of those carry over, but not all.

To leave room for upgrades, Taproot accepts any signature under a key of unknown type. With two kinds of leaf, a key put in the wrong one could then protect nothing. And no SHRINCS signature fits today's 520-byte limit on the items in a script, but simply raising it would let a hostile script make every node do ten times as much hashing.

A short rule prevents each. Chapters [6](06-validation.md) and [7](07-rules.md) work through these and others, and end with [our suggestions in one table](07-rules.md#what-the-first-rules-must-settle).

## Old leaves cannot be made cheaper

A block holds about 4,700 Taproot payments. It would hold up to 3,400 through ECC leaves, and just over 300 through stateless backups. Letting one signature serve many inputs would help, but a later soft fork cannot make an existing leaf cheaper. To reach coins that stay put, such a saving must be in the first rules, or be prepared for in the first wallets. [Chapter 8](08-block-space.md) has the figures, and [Chapter 10](10-shared-signatures.md) shows how to do either.

## SHRINCS, and an alternative

Every backup rests on SHRINCS, so we examine it too. We prove that, with ideal hash functions and deterministic signing, forging is nearly as hard as brute force, even for an attacker who would settle for any one of a hundred million keys. Over that many wallets, this takes [seed phrases of 24 words](appendices/g-many-keys.md#where-the-theorem-stops). We also follow up conduition's warning about [*pruning*](https://conduition.io/cryptography/hypertree-pruning/), a shortcut for slow devices. One seed phrase, used with it and without, can let an observer forge. A small change to key generation, also conduition's, repairs that.

Last, we compare SHRINCS with [FAEST](https://faest.info/faest-spec-v3.0.pdf), a scheme built on AES. With its fast parameters, FAEST is somewhat smaller than stateless SHRINCS and signs about 100 times faster, but verifies two to three times slower than SHRINCS at its slowest. For keys that sign rarely, hash-based signatures can be made as small and still verify faster, so they are the better fit of the two.

A FAEST signature proves one AES call, and proving several gives watch-only addresses, as in [NAEST](https://delvingbitcoin.org/t/3139/1) by nazirk and colleagues. [Chapter 16](16-naest.md) implements NAEST and gives a variant with a security proof. For those who build on FAEST, we show two changes that would reveal the key. One builds on a finding of Cloudflare Research's [vole-mole](https://github.com/cloudflareresearch/vole-mole) project, and bears on a gap in FAEST's proof that [note 000006](../000006-faest/README.md#security-proof) repairs.

## Of independent interest

Several parts do not depend on the proposal.

- [156 test vectors](scripts/vectors/README.md) for SHRINCS 0.2.0 verifiers, in one CSV file, with ten long ones in a second. Most of the invalid ones break a single rule, to catch a port that omits a check. The generator and the planted faults that measure the vectors are beside them.
- A proof of [a 2019 conjecture](appendices/h-second-preimages.md) by the designers of SPHINCS+. For a random function whose inputs are at least as long as the hash, the bound on picking out an input with no second preimage does not grow with the number of targets, each under its own tweak.
- A [bound on forgery over many keys](appendices/g-many-keys.md), with ideal hash functions and deterministic signing, for schemes shaped like SHRINCS that meet five conditions. The family includes pruned SHRINCS and some smaller designs.
- A [search for small parameter sets](scripts/frontier/search.py) of stateless hash-based signatures at 128 bits, under limits on the number of signatures and on the cost of signing and verifying. [A signer and verifier](scripts/frontier/hashsig.cpp) on fixed test keys take the parameters at run time.
- A [signer and verifier for FAEST's proof system](scripts/faest/voleith.h) at the 128-bit level, for any of the statements in [one header](scripts/faest/relations.h). In our tests its signatures [match](scripts/faest/reference.py) those of the reference code, version 3.0.3, on FAEST's four sets at that level.

The signers are written for experiments, are not constant-time and do not clear secrets.

## Proofs and checks

The proofs, with their conditions, are in the appendices. The theorems on many keys, second preimages, the [cover condition](02-disabling.md#the-cover-condition) and shared signatures are also [proved in Lean](lean/README.md). The proofs rest on different assumptions:

- The proofs for SHRINCS and for the backup wallet treat hash functions as random. The proof for the watch-only addresses of [Chapter 16](16-naest.md), which are built on FAEST, adds assumptions about AES.
- The proof for shared signatures depends on SHRINCS and on SHA-256 having no collisions that can be found.
- The proofs for contracts and the opt-out treat signatures as ideal, and the channel's safety relies on a search of every run of a small model.

The scripts evaluate the bounds, test steps of the proofs on small instances, and run the attacks and repairs on our own implementations. [`SOUNDNESS.md`](SOUNDNESS.md) lists each claim with what it rests on.

```sh
./check.sh quick     # pages, the shorter programs, test vectors and stored records, about two minutes
./check.sh one       # the figures, small-scale check and Lean proof of the classical bound of Appendix H
./check.sh full      # also the longer programs, planted faults, sanitizers, fuzzing and all proofs
./check.sh mutants   # small changes of the programs and of the Lean definitions
```

[`REQUIREMENTS.md`](REQUIREMENTS.md) lists what these commands need.

## Contents

After Chapter 1, which ends with [a list of terms](01-output.md#terms), each part can be read alone.

**The proposal**

1. [The output type](01-output.md): two kinds of leaf, five types of key, and what they can express.
2. [Disabling without confiscation](02-disabling.md): a condition that keeps a contract's payouts the same.
3. [The Tripwire](03-tripwire.md): the opt-out, what fires it, and when it takes effect.
4. [The static backup key](04-backup.md): privacy, multisig, restoring and testing.
5. [Hybrids as a guard against bugs](05-hybrids.md), and how to join their parts.
6. [The cost of validation](06-validation.md) for each type of key, and how to bound it.
7. [What is left to specify](07-rules.md): Schnorr or ECDSA, nonces, what is signed, and room for upgrades.
8. [Block space](08-block-space.md) for moving in, for everyday use and for backups.

**Two extensions**

9. [A payment channel](09-channel.md) that survives disabling.
10. [One signature for many inputs](10-shared-signatures.md): a rule that makes a 20-input backup spend 90% smaller.

**SHRINCS**

11. [How SHRINCS works](11-shrincs.md).
12. [The security of SHRINCS](12-security.md): many keys, and a proof of a conjecture from 2019.
13. [Three pitfalls for signing devices](13-signing-devices.md): pruning, making only half a key, and leaking the seed.
14. [Testing a verifier](14-testing.md): 156 test vectors that catch missing checks.

**FAEST**

15. [SHRINCS and FAEST compared](15-faest.md), in size, speed and assumptions.
16. [Watch-only and stealth addresses](16-naest.md) from FAEST, in place of a static key.
17. [Building on FAEST](17-faest-pitfalls.md): two pitfalls and a repaired proof.

The chapters link to [appendices](appendices/) with the full proofs and protocols, and to the [scripts](scripts/README.md) behind the numbers. There is also a list of [references](references.md).
