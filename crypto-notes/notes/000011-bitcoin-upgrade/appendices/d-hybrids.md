# Appendix D. Details for hybrids

This appendix supports [Chapter 5](../05-hybrids.md), in [the terms of Chapter 1](../01-output.md#terms). It states what a hybrid guarantees, works through the failures that fall outside that guarantee, and compares the ways to join the parts.

## What a hybrid guarantees

Let each part sign the input's *sighash*, a hash of the transaction and of the leaf being used, and concatenate the results. [Bindel, Herath, McKague and Stebila](https://eprint.iacr.org/2017/460) show that such a hybrid is unforgeable if any one part is. Their argument also covers bugs in the other parts.

**Proposition.** Suppose that one part is generated, signed and verified correctly, never reuses a state, and shows an attacker nothing but its public key and signatures. Suppose also that the other parts' code, however faulty, has no access to that part's secret key or randomness, or to anything correlated with them but its public key and signatures. Then a hybrid signature on a sighash that the correct part never signed gives a forgery for that part.

*Proof.* Given that part's public key and a signing oracle, run the other parts' code as it is. This needs none of the part's secrets, and reproduces all that the attacker sees. The attacker's signature contains a valid one for that part, on a new message. ∎

Keys hashed from one seed under different tags, as [Pieter Wuille allows](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/215), are as good as independent if the hash acts as a random function, nobody can guess the seed, and the faulty code never holds it. Two cases show why this matters.

**A key used as a seed.** SHRINCS does not hash its 48-byte seed, and copies the last 16 bytes into its public key. Seeding it with 48 bytes of a P-521 secret therefore publishes 16 of them.

**A backdoored device.** A device that holds the seed can hide it in any part's signature. [Connoravila1 shows](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/206) that SHRINCS has room for this. So adding a SHRINCS part undoes a defense that covers only the EC nonce ([Chapter 13](../13-signing-devices.md#a-device-that-leaks-its-seed)).

## What each tree requires

[`trees.py`](../scripts/hybrids/trees.py) goes through the trees that have one key in each of two leaves. It gives a thief every script, and takes a bug in one scheme's code to affect all of that scheme's keys. Write S for SHRINCS, P for P-521 and K for secp256k1. For each key in the ECC leaf and each in the backup leaf, the table lists the schemes needed to spend:

| ECC leaf | Backup S | Backup S + P | Backup S + P + K |
|----|----|-----|----|
| P | P, or S | P | P |
| P + K | P + K, or S | P + K, or S + P | P + K |
| None, or disabled | S | S + P | S + P + K |

A backup gives a thief no new option exactly when it has every part that the ECC leaf has.

## Bugs in nodes

If all nodes accept false signatures for one part, a thief must still sign for the others. That holds when each part is checked against the sighash, and [Bird-of-Prey-2](#bird-of-prey-2) is an exception. If nodes *disagree* about a part, hybrids are no help, because anyone can make an output of their own with which to split the chain.

A verifier that skips a part accepts every honest spend. So test vectors should include, for each part of each type, a signature in which only that part is wrong, in the manner of [Chapter 14](../14-testing.md).

## Reused state

[`hidden_reuse.py`](../scripts/hybrids/hidden_reuse.py) runs a wallet whose four hybrid keys share a SHRINCS part, and which wrongly keeps a separate state for each. From one transaction that spends all four, it forges a SHRINCS signature that verifies. The median cost is $2^{18}$ hashes after four uses of a one-time key, and $2^{39}$ after two ([`wots_reuse.py`](../scripts/shrincs/wots_reuse.py)). After four uses it exceeds $2^{24}$ about once in a hundred cases, as in the script's own transaction. The forgery works for any message, so it also opens any leaf that holds the same SHRINCS key alone.

To detect reuse, compare the positions of the one-time keys, which stateful signatures give in the clear. Compare them among all keys with the same public seed and stateful root, since keys that are pruned differently can share both ([Appendix I](i-signing-devices.md#pruning)). This needs no secrets. But a signature on a replaced transaction never reaches the chain, so watching the chain is only an alarm, and no substitute for keeping state.

## A shared nonce

Take Schnorr signatures in any two groups, of distinct prime orders $n_1 > n_2$, with secret keys $d_1$ and $d_2$. With one nonce $k < n_1$ and public challenges $e_1$ and $e_2$, a hybrid signature reveals

$$s_1 = k + e_1 d_1 \bmod n_1, \qquad s_2 = k + e_2 d_2 \bmod n_2.$$

By the Chinese remainder theorem, these are one equation $s = k + e d \bmod n_1 n_2$, in which $d$ stands for both keys. Its nonce is too short by a factor of $n_2$. That is the mistake that [roasbeef recalls](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/7) from PuTTY, with 256 bits missing where PuTTY lacked nine, and the same key recovery applies.

[`shared_nonce.py`](../scripts/hybrids/shared_nonce.py) runs it on these equations. With the nonce shared, four signatures under one hybrid key gave both secrets in all of 40 trials, half of them with a 256-bit $e_1$ and half with a full-width one. With independent nonces, none of 40 trials did. A fresh key for each address is no protection from someone who knows the keys' offsets from their parents, as the holder of a descriptor does. Subtracting each offset, times its challenge, leaves the same equations under the parent keys. Taproot's signers negate about half of their nonces. The script allows for that by guessing, for each signature, whether the two signs agree.

Two separate signers, each deriving a nonce from its own key, cannot make this mistake. It is open to code that treats the hybrid as one scheme, with one nonce to generate or store.

## Joining the parts

Someone who can sign for only some parts of a hybrid cannot forge, and no part can be lifted into another leaf. What they can do is take a signed transaction, and replace their part with a different valid one. Below, the "EC part" is all the parts but SHRINCS.

### What a replacement costs

Signatures do not affect a transaction's identifier, so the altered transaction pays the same people and keeps its identifier. Having two versions in circulation can slow the relay of blocks. But the main harm comes if the new signature is larger. The fee is fixed, so a heavier transaction pays a lower rate and can take longer to confirm.

An EC signature can be given a fixed length. Taproot's has 64 bytes and an optional one for the sighash type, which the parts of a hybrid should share. A SHRINCS signature varies: replacing a stateful one with a stateless one takes the smallest such hybrid input from 1,001 WU to 6,230 ([`weights.py`](../scripts/weights.py)). Wuille and conduition [weighed these replacements](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514) before the proposal.

### Letting one part sign the other

In [Pieter Wuille's](https://delvingbitcoin.org/t/3288/1) *sequential* hybrid, the EC key signs first, and SHRINCS then signs the EC signature along with the sighash. Bindel, Herath, McKague and Stebila call this strong nesting, and show that it too is unforgeable if either part is. It adds no bytes, leaves both schemes as they are, and stops the replacement of one part:

| Hybrid | With only the EC key | With only the SHRINCS key |
|---|-----|-----|
| Concatenated | Can replace that part, at the same size | Can replace that part, at any size |
| Sequential | Can replace nothing | Can replace that part, at any size |

Nothing worse is possible if each input is signed once and each scheme is *strongly unforgeable*, so that its signatures cannot be altered without the key. An attacker must then keep the part whose key they lack, and everything that it signs. Two concatenated signatures on one sighash could be mixed by anyone, as [conduition notes](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514/6). [Chapter 12](../12-security.md) proves strong unforgeability for SHRINCS, given ideal hash functions and a deterministic signer that never reuses state. Schnorr signatures have it and ECDSA signatures do not, as [BIP 340](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki) explains. Anyone could alter an ECDSA part of a concatenated hybrid, unless the rules accept only the smaller $s$ ([Chapter 7](../07-rules.md#schnorr-or-ecdsa)). In a sequential hybrid, doing so takes the SHRINCS key, which signs every byte of the other part.

The sequential hybrid has three costs:

- An interrupted signer may sign the same sighash again from the same state. That normally repeats the SHRINCS signature, since stateful signing is deterministic. But here a fresh EC nonce, which BIP 340's signer draws when it has randomness, changes what it signs, as [seduless noticed](https://delvingbitcoin.org/t/3288/19). An observer of both attempts can forge the SHRINCS part at a median cost of $2^{39}$ hashes ([Appendix I](i-signing-devices.md#leave-room-for-an-exhausted-state)). Protocols in which several parties contribute to the nonce generally need a fresh one each time.
- Two hybrids in one script can no longer share a SHRINCS signature, as they do in [Chapter 1](../01-output.md#why-whole-leaves-are-disabled). Signing both from one state would reuse it.
- SHRINCS cannot sign until the EC signature is final. That obstructs *adaptor signatures*, in which one party hands over an incomplete EC signature for another to finish later.

For a Schnorr signature $(R, s)$ the last cost is easy to avoid: let SHRINCS sign the sighash and $R$ alone, or each $R$ if there are two EC parts. An attacker with only the EC key must keep $R$. For a given key, sighash and $R$, a verifier in the style of BIP 340 accepts just one $s$ below the group order, so the EC part still cannot be replaced. And $R$ is known before the signature is finished. The other two costs remain. As with concatenation, only the EC part waits for the adaptor's secret, so that condition is no stronger than the curve.

### Bird-of-Prey-2

Jonas Janneck's [Bird-of-Prey-2](https://eprint.iacr.org/2025/1844) protects both parts, by changing the EC scheme itself. SHRINCS signs the sighash, the EC public key and $R$, and the Schnorr challenge is a hash of that signature. Without the key there, anyone could move a signature on one sighash to a related key. The verifier recomputes $R$, which saves 66 bytes on P-521 and, as [Wuille notes](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514), gives up batch verification.

A stateful signer needs care with the nonce. A fresh one from the same state reuses the one-time key, and the same one from another state, or from the stateless mode, gives two challenges for one $R$, which reveal the EC key. A lone deterministic signer avoids both by deriving the nonce from both parts' secret keys, the sighash, the mode, the state and the public point of any adaptor. Another adaptor point changes $R$, and so needs a new state, as another sighash does. Stateless signing must be deterministic too, since a fresh randomizer again gives two challenges for one $R$. Signers of an aggregate EC key in general cannot safely derive nonces this way or repeat them, as BIP 340 warns, so in any hybrid whose SHRINCS part signs $R$ they must take a new state for each attempt.

An [IETF draft](https://datatracker.ietf.org/doc/draft-prabel-cfrg-suf-hybrid-sigs/) by Prabel, Wang, Janneck, Reddy and Preuß Mattsson specifies a hybrid of this form, beside the sequential one. Its guarantee against someone with the post-quantum key assumes that no signature fits two messages. For SHRINCS this holds only up to $2^{67}$ classical trials, and fewer quantum ones ([Appendix G](g-many-keys.md#where-the-theorem-stops)). We see no attack in that, since the search needs a free choice of both messages, which an honest signature on an unpredictable $R$ denies. But the draft also requires what Janneck calls *random-message validity*, a second-preimage form of the assumption, and that sets the level. The SHRINCS part fixes the challenge, so anyone can pick $s$, compute $R$ and hope that this part verifies on that $R$ and a sighash of their choice. Each try has a chance of about $2^{-128}$ and needs neither key. So this hybrid rests on SHRINCS's 128-bit hashes even while the curve holds, which the three hybrids above do not. For the same reason, it is no guard against a verifier that skips the SHRINCS part: that verifier accepts anyone's spend.

SHRINCS's [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) and Wuille both judge Bird-of-Prey-2 too complex for the benefit in Bitcoin.

[`combiners.py`](../scripts/hybrids/combiners.py) runs all four hybrids, with Schnorr signatures over P-521. It demonstrates the replacements, adaptor signatures, a forgery after retries, the recovery of an EC key from a repeated nonce, the move to a related key, and verifiers that skip a check.

### Bounding the size in script

No way of joining the parts restrains a cosigner, who holds all of their own keys, as [Wuille says](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514/5) of multisig. They can agree to a fee while using a stateful signature, and then broadcast with a stateless one.

A script can prevent this by checking the signature's length with `OP_SIZE`, as the payment channel of [Appendix A](a-channel.md) does. The same check stops anyone with the SHRINCS key alone from adding weight. Such a leaf no longer serves a signer who has lost their state, so the output should keep another leaf, for the same keys, that accepts stateless signatures. A cosigner cannot switch to that leaf alone, since the other signers have signed only for the first. None of this restrains a party on an input that it owns alone.

The check must admit nothing longer than the signature on which the fee was set. This suits a balanced tree, whose signatures all have one length. In an unbalanced tree, each signature but the last is 16 or 17 bytes longer than the one before. An exact check then ties the output to one level of the tree, and an upper bound leaves the difference open to abuse. Under the sharing rule of [Chapter 10](../10-shared-signatures.md), a five-byte reference to another input's signature passes an upper bound and fails an exact check.

For this to work, PQC leaves must let a script see a signature's length, although it exceeds today's 520-byte limit on the items that scripts handle. [Chapter 6](../06-validation.md) shows how to allow that safely.

---

[Contents](../README.md#contents)
