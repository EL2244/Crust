# 4. The static backup key

The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) says that "users can retain ECC-based workflows with a static SHRINCS key as backup". In such a workflow, the secrets stay on a signing *device*. An ordinary computer, its *host*, holds a *descriptor*: the public keys and other data from which it derives a fresh EC key for each address.

SHRINCS keys cannot be derived in that way. So [shinobi](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/120) and [Pieter Wuille](https://delvingbitcoin.org/t/3288/22) picture one SHRINCS key per device, the same in every output.

That works, but the backup is not idle while it waits. From the first day it shows in every spend, it can itself spend, and every restore depends on it. We take these in turn, and arrive at a wallet that handles all three.

## It shows in every spend

A spend through the ECC leaf carries a Merkle path, which in a two-leaf tree is the backup leaf's hash. If that leaf is the same at every address, so is its hash. As [bitgould explains](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/203), anyone can then link all the wallet's spends, though the backup has never been used.

![Two spends from one wallet, drawn twice. Each shows its own EC key and the hash of its backup leaf. Without a salt the two hashes are equal. With a secret salt they differ.](figures/backup.svg)

[conduition's wallet design](https://groups.google.com/g/bitcoindev/c/5tLKm8RsrZ0/m/WE-R3z85AAAJ) has the remedy. Each backup leaf gets a different *salt*, 16 bytes that the script discards. This adds 18 WU to a backup spend, and nothing to an ECC spend.

conduition also asks that the salt be unguessable, and a wallet that overlooks this will seem fine at first. Suppose that the salt is just the address's number. The hashes all differ, and nothing is linked. Then the owner makes one backup spend, perhaps as a test, which publishes the static key. Now anyone can hash that key with salts 0, 1, 2 and so on, and pick out the wallet's whole history.

A [hybrid](01-output.md#terms) of the SHRINCS key and a fresh EC key per address can replace the salt, as [moonsettler points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/210). It falls into the same trap if it reuses the ECC leaf's key, since each ECC spend then shows the observer which value to try.

With salts derived from a secret in the descriptor, keys and scripts link backup spends only to one another ([Appendix C](appendices/c-backup.md#what-an-observer-can-link)). The flow of coins still shows: a backup spend of change points to the payment that made it.

## It can spend from the first day

A backup leaf need not wait until the ECC leaves are [disabled](01-output.md#terms). Whoever slips their own key into it can take the coins at once.

Imagine a device that has added P-521 for the ECC leaves but put off SHRINCS, which its everyday spends never use. It checks the ECC leaf, and takes the backup leaf's hash from its host. A compromised host supplies a leaf with its own key. Payments arrive, the device spends them as usual, and the host can empty the wallet whenever it likes.

So even a device that does not yet sign with SHRINCS cannot take the backup key on trust. It must derive that key, as [shehzanmaredia](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/195) expects, or get it from another trusted device. And it must rebuild the whole tree for every address that it shows or sends change to.

Multisig needs one step more. In a 2-of-3 wallet, the host can show each device a descriptor in which only the other two SHRINCS keys are replaced. Every EC key is right, and each device finds its own backup key, yet the host holds two of the three. The owners should therefore check, as is good practice today, that every device shows "2 of 3" and the same first address. The addresses agree only if the devices were given the same keys.

## Every restore depends on it

Even an ECC spend needs the backup leaf's hash. An owner who has only a seed phrase must therefore regenerate exactly the same SHRINCS key, or lose the use of both leaves.

[onedigitmoney points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64) that a phrase does not determine that key. It also depends on the *shape* in which the stateful mode's one-time keys are arranged, and on any shortcuts taken for speed ([Chapter 13](13-signing-devices.md)). A wallet standard has to fix these.

For a static key, it is best to do without the stateful mode, an option that onedigitmoney raises. As [achow101 observes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/113), a wallet that cannot tell whether it was restored cannot trust its state, and here one reuse of that state would put every address at risk. The [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) lets a signer close the stateful mode, by putting a public constant in place of its root, though its rule for valid keys needs [an exception](appendices/i-signing-devices.md#constant-roots) for that. Then there is no shape to record and no count to keep. The price is that every backup spend is stateless, at about 6,000 WU.

## Testing the backup

onedigitmoney and [bruno](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/131) ask how an owner can know that the backup works before it is needed. The natural test is a small spend through it. That shows that someone can sign today. It does not show that nobody else can, or that the phrase will give the same key in other software. A verifier cannot see how a signer derived its secrets, so a device that derives them in its own way still signs validly.

Two checks that need no transaction narrow these gaps. One is part of onedigitmoney's self-test: the device regenerates its key and rebuilds the tree. The other, a conformance test of the kind that bruno asks for, is a *test vector*: a published seed with the key and a signature that it must give. We planted faults in a wallet, and tried each check:

| Fault | ECC spend | Backup spend | Rebuilding | Test vector |
|--------|---|---|---|---|
| The host adds a leaf of its own | misses | misses | **finds** | misses |
| The device's SHRINCS code has a faulty hash function | misses | **finds** | misses | **finds** |
| The device derives SHRINCS's secrets its own way | misses | misses | misses | **finds** |

No check shows that the seed is secret. A backup spend is still worth making, since it exercises the code that builds the transaction. A throwaway seed is safer for this, because a backdoored device can [hide its seed](13-signing-devices.md#a-device-that-leaks-its-seed) in a stateless signature. Make the test before the device holds the real seed, which it could hide there too.

## A wallet that does all this

[Appendix C](appendices/c-backup.md) builds conduition's salted leaf into a wallet for one signer or several, with [code and test vectors](scripts/backup/). It comes to four rules:

1. Hash the backup key from the wallet's seed in one fixed way, under a label that names that way. The key is [no stronger than the seed](12-security.md#what-the-proof-covers), so prefer 24 words. Never derive it from an EC secret, or one leak gives away both.
2. Close the backup key's stateful mode, with a constant that is the same for everyone.
3. Salt each backup leaf from a secret in the descriptor.
4. Have every device rebuild every tree, from a descriptor that the owners have checked on all of them.

Two more choices come before the first deposit. Our code's backup is plain SHRINCS, and [Chapter 5](05-hybrids.md#a-thief-picks-the-leaf) gives the case for making it a hybrid. [Chapter 10](10-shared-signatures.md#can-this-be-added-later) offers a third leaf, which a later soft fork could make cheaper to spend.

A wallet that wants its backup spends unlinked too needs a key for each address. Its device can export a pool of them, as [Kudinov and Nick](https://eprint.iacr.org/2025/2203) and onedigitmoney suggest. A thousand keys would take 13 minutes on [21Fruits's microcontroller](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/180). [Chapter 16](16-naest.md) looks at a scheme whose keys a host can derive.

## Keeping the key in an HSM

The proposal also says that the stateless mode uses the algorithms of a standard, FIPS 205, "allowing post-quantum HSMs to sign". It does, with its own parameters. As [rijndael points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/16) and [conduition confirms](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/42), a hardware security module (HSM) needs support for them. [Jonas Nick reports](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/116) that in software this means changing a few constants.

If the HSM is to generate the key, it needs that support before the first deposit, and the key needs its own backup, since no phrase restores it. And an HSM that only signs cannot rebuild a tree, so something other than its host must check the addresses. That check includes the stateful root, which such an HSM leaves for its host to fill in ([Chapter 13](13-signing-devices.md#a-device-that-makes-half-a-key)).

---

[Contents](README.md#contents) · Next: [Hybrids as a guard against bugs](05-hybrids.md)
