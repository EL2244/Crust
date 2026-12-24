# 5. Hybrids as a guard against bugs

The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) offers hybrids of SHRINCS, its hash-based signature scheme, with elliptic-curve keys because "wallet implementation problems are a concern", above all with stateful signing. Suppose that a wallet loses count, and signs two transactions with one one-time key. Whoever sees both can forge in about $2^{39}$ hashes. But if the key is SHRINCS + P-521, the forger needs a P-521 signature too. That guard costs 199 WU.

A hybrid covers any leak that is confined to one part, in that a thief must still sign for the others. Other failures pass through a hybrid, and some become easier:

| Failure | With a hybrid |
|--------|----|
| One part reuses its state, or leaks its key | Covered |
| Nodes accept false signatures for one part | Covered |
| The wallet's seed is weak or stolen | No change |
| The wallet signs the wrong transaction | No change |
| One part's key is lost | More keys to lose |
| Two parts share a secret | A new way to leak both |

The middle rows matter in practice, as [Greg Maxwell's list](https://delvingbitcoin.org/t/3485/66) of recent wallet failures shows. Covering them takes two devices with separate seeds, each checking what it signs. The other rows are the subject of this chapter.

## A thief picks the leaf

A hybrid guards one leaf, and an output is [only as safe as its weakest](https://delvingbitcoin.org/t/3288/6). For a wallet with a P-521 key in its everyday [ECC leaf](01-output.md#terms), these are the signatures needed to spend, with each of two backups, before and after ECC leaves are disabled:

| Backup leaf | Before disabling | After disabling |
|----|----|----|
| SHRINCS | P-521 **or** SHRINCS | SHRINCS |
| SHRINCS + P-521 | P-521 | P-521 **and** SHRINCS |

The plain backup is a second way in. If the wallet's new SHRINCS code makes a guessable key, the coins can be stolen before that key has ever signed. The hybrid backup closes that way. While the ECC leaf works, neither backup does anything about a bug in the P-521 code.

So a thief needs a scheme's signature only if every leaf requires it. The proposal calls its hybrids with secp256k1 "additive", meaning that a spend still needs today's kind of signature too. That is true of each such key, but true of an output only if both leaves have one.

The authors [made the key types of PQC leaves mirror those of ECC leaves](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/65), which gives wallets a simple rule. Let the backup's type be the ECC leaf's type plus SHRINCS. Then a leak confined to one scheme's keys lets a thief in only if it would have done so with no backup at all.

## The owner needs every part too

The same table says what the owner needs. With the plain backup, an owner whose P-521 signer fails can still spend with SHRINCS. With the hybrid, they cannot. [Specter1](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/111) notes that hybrids raise the risk of being locked out.

That risk outlasts disabling. A custodian who retires their EC keys once the ECC leaves are gone has destroyed a hybrid backup with them. Wallets and nodes must support every part for as long as any coin depends on it.

So a hybrid backup trades a risk of theft for a risk of lockout. For an output that relies on an ECC leaf anyway, the trade appears good, because a test can show that a key works, and no test shows that it is secret. If all of the backup's parts are static, one test signature tries them for every address. It should stay private, since a backdoored device can [hide its seed](13-signing-devices.md#a-device-that-leaks-its-seed) in the SHRINCS part.

## State reuse is hidden, not cured

A reused one-time key stays forgeable for good, even if the wallet goes on to sign statelessly. The hybrid is down to its EC part, and nothing tells the owner.

Hybrids can even invite the mistake. Suppose that a wallet joins one static SHRINCS key to a fresh EC key at each address. Every hybrid key then looks new, and software that keeps a count for each key starts them all at zero. Spending four such outputs uses one one-time key four times, after which we forge the SHRINCS part in seconds. The state must belong to the SHRINCS part, whatever it is joined to.

Happily, reuse is easy to see, because a stateful signature names its one-time key. Software that watches the wallet should look for two different signatures that name the same one. The owner can then move the coins to a new key.

That helps owners who spend through PQC leaves routinely. It promises less to a backup. As [onedigitmoney observes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64), the guard lasts only while nobody else can sign for the EC part, and a backup is meant to work whether or not that is so. A hybrid is therefore no reason to let a backup key sign statefully.

## One nonce for two parts leaks both keys

[vnprc asks](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/183) for confirmation that adding a part cannot reduce security. It cannot make forgery easier, provided that each part signs just the transaction and that the parts' secrets are independent. [Pieter Wuille warns](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/215) against sharing a key between them. Sharing a *nonce*, the fresh secret that masks the key in each EC signature, is as dangerous and harder to notice.

Two key types have both a P-521 part and a secp256k1 part. Say that both use Schnorr signatures, and that the signer draws one perfectly random nonce for the first and reduces it for the second. Either nonce, examined alone, is as random as it should be.

But the pair publishes two masked values, of 521 and 256 bits, under one 521-bit mask. So each pair leaks about 256 bits of information on the keys, which have 777 between them. With this bug, a few signatures under one key give away both secrets. It is the familiar leak from a short nonce ([Chapter 7](07-rules.md#a-short-nonce-gives-the-key-away)), in a form that neither part's signatures show alone.

The repair is for each part to make its own nonce, just as it would outside a hybrid. The rules for signers can require that, and give test vectors for whole hybrids.

## Joining the parts

The proposal leaves open how the parts are joined. We would concatenate them, as the SHRINCS [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) suggests, with each part signing the same message.

[Wuille suggests](https://delvingbitcoin.org/t/3288/1) instead that SHRINCS also sign the EC signature, so that nobody with just the EC key can replace it. But as [seduless noticed](https://delvingbitcoin.org/t/3288/19), this gives wallets a new way to reuse state. Signing one transaction twice from one state is normally harmless, since the same signature comes out. If the EC signature changes between attempts, the one-time key has signed two messages.

That does the greater harm. As [ZmnSCPxj argues](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/167), a replaced EC signature matters little since SegWit. It leaves a transaction's payments and identifier as they were, and at a fixed length its size too. [Appendix D](appendices/d-hybrids.md) compares these two designs and two others, and has the details and scripts for the rest of this chapter.

---

[Contents](README.md#contents) · Next: [The cost of validation](06-validation.md)
