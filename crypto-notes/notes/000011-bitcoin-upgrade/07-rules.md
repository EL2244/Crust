# 7. What is left to specify

The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) is a "high level design". It calls its scripts "Tapscript-like", after Taproot's, and leaves the exact rules to Bitcoin Improvement Proposals (BIPs). The natural way to write those is to copy Taproot's rules, and most of them carry over. Two could cost users their coins if copied: the way that a signer makes its nonces, and the treatment of unknown keys, versions and opcodes.

## Schnorr or ECDSA

As [achow101 points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/113), P-521 is a curve and not a signature scheme. The proposal does not name the scheme, and its readers hope for two things that pull apart.

One is to [keep protocols such as MuSig2](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/7), in which several people sign as one key. Those are built on Schnorr signatures, as Taproot is. The other is to [use existing signing hardware](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/10) and libraries, which [mostly offer ECDSA](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/191).

The proposal wants users to keep their present workflows, so we assume Schnorr. To serve existing hardware too, the BIPs would add ECDSA variants of the key types. Anyone can alter an ECDSA signature $(r, s)$ to $(r, -s)$, so the rules should accept only the smaller $s$, at a fixed length. A wallet can convert a device's output to that form.

## A short nonce gives the key away

A Schnorr signature publishes

$$s = k + e d \bmod n.$$

Here $d$ is the secret key, $e$ is a public hash called the *challenge*, and $n$ is the order of the group. The *nonce* $k$ is a fresh secret. To hide $d$, it must be spread evenly over all $n$ values.

Suppose instead that $n$ has five digits, and the others have two. With $k = 17$, $e = 53$ and $d = 42$, the sum is 2,243, too small to be reduced. Anyone can divide 2,243 by 53 and read off the key, 42.

That is what happens if Taproot's signature scheme, BIP 340, is ported to P-521 line by line, which [it warns](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki) can be unsafe. Its keys, nonces and challenges all have 256 bits, while $n$ now has 521. We [made that port](scripts/schnorr/port.py). Its signatures verify, but with so short a nonce, that same division gets the key from a single one. With everything widened but the nonce, it takes two.

Nor is a 512-bit nonce wide enough. [roasbeef](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/7), who raised the question of widths, recalls that this mistake exposed the P-521 keys of the SSH client PuTTY after about 60 ECDSA signatures. They suggest a hash with longer output, such as SHAKE256.

SHA-256 can do the same job. Hash the input three times under different tags, join the results, keep 521 bits and reduce modulo $n$. The bias is negligible, because $n$ is so close to $2^{521}$. The same function can make keys from a wallet's seed, and the offsets by which child keys are derived. Keys need the width too, as [Pieter Wuille warns](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/215). One of 256 bits can be found from its public key in about $2^{128}$ steps, as on today's curve. So can any key made from a 12-word phrase, which has 128 bits.

The challenge hides nothing, and can stay at 256 bits, as in [Chapter 6](06-validation.md). BIP 340 declines to halve its own, because a dishonest cosigner could then find collisions. At 256 bits they cost what they cost today. The challenge should still hash the key, as BIP 340's does, or a signature could be moved to a related key.

A test that signs and then verifies will miss a short nonce. So the BIP should give a nonce function, as BIP 340 does, and exact signatures to compare with. The SHRINCSnet prototype [publishes such vectors](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/180) for its own scheme. We provide a short [example](scripts/schnorr/schnorr.py) of ours, with [its vectors](scripts/schnorr/vectors.out). [Note 000002](../000002-fast-p521-p384/examples/schnorr/SPEC.md) has another, with SHAKE256. A nonce function of this kind is for a single signer, as BIP 340 says. Protocols such as MuSig2 draw random nonces, which also need the full width.

## Seven spare bits

A 521-bit number takes 66 bytes, with seven bits left over. That gives an old check new importance.

BIP 340 has the verifier check that $s < n$. Today a verifier that forgets is never caught out, because $s + n$ practically never fits in 32 bytes. In 66 bytes it always fits. Anyone could then rewrite any signature so that careless nodes accept it and careful ones do not. Our vectors test for this.

The spare bits also have a use. BIP 340 saves a byte by leaving the sign of $y$ out of each point, so signers must negate half of their keys and nonces to match. Here the sign fits for free. Our example keeps it, and needs no negation.

## What is signed

A signature covers the input's *sighash*, a hash of the transaction and of the leaf being used. Taproot's sighash suits [hybrid keys](01-output.md#terms), with one sighash for all the parts. It names the leaf and its version, so one part of a signature cannot be moved to another leaf that asks for less.

Within one leaf, keys that share a part also share its signature, whether the signer meant that or not, unless an `OP_CODESEPARATOR` runs between their checks. [Chapter 1](01-output.md#why-whole-leaves-are-disabled) makes use of this, but a wallet that checks a script for repeated keys must compare their parts. [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki) puts a key version in the sighash, so that signatures cannot move between key types. Writing the key's type there would leave only keys of the same type to share.

The BIPs also have to name the *context*, a constant string that SHRINCS signs along with every message.

## A key in the wrong leaf

Taproot leaves room for new signature schemes by a simple rule: under a key of unknown type, any nonempty signature passes. A soft fork can later define the type, and demand a real signature. [ZmnSCPxj](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/90) and [salvatoshi](https://delvingbitcoin.org/t/3288/21) keep this rule, in designs with one list of key types.

Yet the proposal has [two kinds of leaf](01-output.md#terms), ECC and PQC, told apart by a version byte, each with its own key types. Suppose that each treats the other's types as unknown, and that a wallet gives its backup, a PQC leaf, the ECC version by mistake. Its SHRINCS key is then never checked. Anyone who knows the wallet's scripts, and can get a transaction mined, can take its coins. Meanwhile its everyday spends work perfectly.

The same goes for a plain P-521 key in a PQC leaf, or a 32-byte Taproot key in either. Code adapted from today's wallets might also leave Taproot's own version byte in place, and Taproot's rule for an unknown version is to pass the whole script.

It has the same rule for a script that contains an undefined opcode (`OP_SUCCESS`), which 87 of the 256 byte values are. Today's keys are short enough to be pushed with a length byte alone, and a hybrid key is not. Pushed in the old way, it is read as opcodes, and [about nine in ten](scripts/schnorr/leaves.py) of such leaves pass.

These mistakes are foreseeable, so the rules should make each of them fail, and pass only values that are expressly reserved for upgrades. Nobody can then spend through a leaf with the wrong key or version. That locks the coins if they have no other, but it lets no thief in. No upgrade is lost, since a soft fork can give any scheme one of the reserved values.

An opcode can be reserved as a script's first byte only, and fail the script anywhere else, even in a branch that is not run. BIP 342 notes that such a prefix is enough to introduce a new language. Fewer than one in a hundred of the badly pushed leaves then even run, provided that no reserved opcode equals a key's length.

[Pieter Wuille](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/202) and [conduition](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/207) would write a key's type as one prefix byte, as salvatoshi does. A key written without it has its first byte read as the type, and that may be a reserved value. So the lengths of bare keys should fail whatever the first byte, and the values 2 to 4, which begin the usual encodings of points, should not be reserved. ZmnSCPxj would label each part, and have nodes skip just the unknown ones. A PQC leaf must then insist on a SHRINCS part beside any EC part. Otherwise a dummy part of a few bytes would give the opt-out of [Chapter 3](03-tripwire.md), a permanent leaf that an EC key alone can spend.

## What the first rules must settle

A later soft fork can add a key type or [a kind of leaf](https://delvingbitcoin.org/t/3288/1), but coins must move to use it, unless they have a [spare leaf](10-shared-signatures.md#can-this-be-added-later). Such a fork can tighten an existing leaf's rules only at the risk of freezing coins, and it cannot loosen them. So these points belong in the first BIPs:

| Subject | Suggestion | Chapter |
|---|---------|--:|
| Contracts | State the cover condition | [2](02-disabling.md#the-cover-condition) |
| Tripwire | Specify its address and its cutoff. Accept, close or price the opt-out | [3](03-tripwire.md) |
| Backup keys | Specify their derivation and salt, and a constant root that closes SHRINCS's stateful mode | [4](04-backup.md#a-wallet-that-does-all-this) |
| Hybrids | Concatenate the parts, each with its own nonce | [5](05-hybrids.md) |
| Validation | Set the charges, make an input's weight its budget, limit it to 1,000 checks, and restrict large items | [6](06-validation.md) |
| Signatures | Name the scheme, the challenge's length and a full-width nonce function, with test vectors | 7 |
| Unknown types, versions and opcodes | Fail all but the values reserved for upgrades, and choose those so that mistakes miss them | 7 |
| Block space | Let inputs share a signature, or reserve a key type for that, and let items be long enough for a record | [8](08-block-space.md), [10](10-shared-signatures.md) |

---

[Contents](README.md#contents) · Next: [Block space](08-block-space.md)
