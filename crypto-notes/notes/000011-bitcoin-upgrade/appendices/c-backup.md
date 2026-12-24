# Appendix C. A wallet with a static backup key

This appendix specifies the wallet of [Chapter 4](../04-backup.md), shows that its keys and scripts do not link its ECC spends, and lists the faults that we tried on it.

The tree of scripts and the salt in the backup leaf are from [conduition's design](https://groups.google.com/g/bitcoindev/c/5tLKm8RsrZ0/m/WE-R3z85AAAJ), which also gives a full hierarchy of keys. We keep just one level, the account, and add what is particular to SHRINCS. We use the smallest key type in each leaf. To make the backup a hybrid, as [Chapter 5](../05-hybrids.md) suggests, hash each further part from the seed under its own label, and keep it static like the SHRINCS key.

## Keys

A device hashes its seed and an account number, under three different labels, to get:

- a P-521 secret key $d$, with public key $P = dG$;
- the 48 bytes from which SHRINCS generates a key;
- a 32-byte *chain code*, which it will share only with its host and cosigners.

The SHRINCS key is computed in full, without [pruning](../13-signing-devices.md), and its label says so, as in the [repair](i-signing-devices.md#pruning) for signers that prune differently. Its stateful root is then replaced by a fixed, nonzero constant, which needs the exception described in [Appendix I](i-signing-devices.md#constant-roots). The device exports $P$, the SHRINCS public key and the chain code. It uses each account for only one wallet. Otherwise backup spends would link the wallets, and a cosigner in one could watch any other whose exports it has seen.

All wallets use the same labels, so one guess at a seed is tested against all of them. The seed should therefore have 256 bits. [Appendix G](g-many-keys.md#where-the-theorem-stops) gives the loss for 128.

## Addresses

The descriptor of a $k$-of-$n$ wallet is $k$ and the $n$ exports, sorted. A single signer has $k = n = 1$. The descriptor's hash is the *view key* $v$, which outsiders cannot guess because it covers the chain codes.

An address has a *position* $j$: its number, and whether it is for change. Its salt is a 16-byte hash of $(v, j)$. Each device's EC key there is $P + tG$, where the *tweak* $t$ is a hash of $(v, j, P)$, as wide as the group's order ([Chapter 7](../07-rules.md)), since the proof below needs it to be uniform. Whoever breaks the curve could link the keys of a narrower tweak, and anyone could link multisig keys that share one. For one signer the two leaves are:

```
ECC leaf       <P + tG> OP_CHECKSIG
backup leaf    <salt> OP_DROP <SHRINCS key> OP_CHECKSIG
```

For several, each leaf lists all $n$ keys and counts $k$ signatures. An input weighs 402 WU through the first leaf and 6,049 through the second. For 2-of-3, the figures are 676 and 11,934.

As in today's wallets, the host knows each $t$, so a bug that leaks one address's secret key $d + t$ gives the host $d$ ([Gutoski and Stebila](https://eprint.iacr.org/2014/998) study this). That is why the SHRINCS key comes straight from the seed, as [Pieter Wuille describes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/215). Were it derived from $d$, even by the one-way step known as *hardened* derivation, the same bug would give away the backup. So would a break of the curve, to anyone who holds the descriptor. conduition's design also keeps the two apart.

A single signer restores from the seed and the account number. A multisig needs $k$ seeds with their account numbers, and the descriptor. Either can then spend with no state and with ECC leaves disabled, which is what [bruno](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/131) asks wallets to demonstrate.

[`wallet.py`](../scripts/backup/wallet.py) has the encodings and prints the test vectors. Its leaf versions and key-type bytes are placeholders, since the [proposal](../01-output.md#terms) leaves them open.

## What a device checks

**Its own code.** It reproduces the test vectors, which include a deterministic signature, since the public key depends on only a few of the signer's secrets. That signature has its own context string, so it is not valid in a transaction.

**The descriptor**, at setup and after a restore. The device regenerates its export from the seed, using nothing cached, and finds it in the descriptor. If it stores its secret key, it compares that too, since [one part of it](i-signing-devices.md#compare-a-signature-with-an-independent-one) does not show in the export. It checks that no key is repeated and that every stateful root is the constant. It then stores the descriptor, and shows the threshold, the number of signers and the first address. At setup the owners compare these on all $n$ devices, and after a restore they compare them with their records.

Equal addresses have equal leaves, barring a hash collision. So if $n$ honest devices with different seeds show one address, its backup leaf holds their $n$ keys and no other. Its EC keys depend on $v$, so the devices also hold the same descriptor, and agree on every later address.

**Every output** that it shows as an address or treats as change. The device rebuilds the Merkle root from the stored descriptor, and refuses if it differs.

**Every input**, in the same way, as [martinus suggests](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/171). Here a mismatch calls for a warning rather than a refusal, since an ECC spend may be the only way to rescue the coins.

These checks take the device to be honest. A backdoored one can leak its seed through any backup spend, since that is stateless. The device therefore signs deterministically, so that each signature can be [compared with a second device's](../13-signing-devices.md#a-device-that-leaks-its-seed) before it is published.

## What an observer can link

Let an observer know every device's $P$ and SHRINCS public key, but not $v$. It sees a wallet's $N$ addresses and any spends from them. Only its queries to the hashes are limited, so it may have broken the curve.

Compare this with an ideal wallet, which has independent EC keys and salts at each address. Unless an address is spent through its backup leaf, the ideal wallet also puts a random string in place of that leaf's hash. Nothing in the keys or scripts of such addresses ties them together, beyond their $k$ and $n$. That is the privacy that conduition describes, in [a reply to Kudinov](https://groups.google.com/g/bitcoindev/c/gOfL5ag_bDU), for a static key with a pseudorandom salt.

**Proposition.** Model the hashes as random oracles, take $v$ to be uniform, and ignore the bias in reducing a hash to a tweak. Fix which addresses are spent through which leaves, by which devices and in which transactions. Let each EC signature be computed from the address's secret key, the message and fresh randomness alone. An observer who makes $Q$ classical queries tells the two wallets apart with advantage at most

$$\frac{Q}{2^{256}} + \frac{NQ}{2^{128}} + \frac{N^2}{2^{129}}.$$

With $Q$ quantum queries, the bound is $2Q\sqrt{N}/2^{64} + N^2/2^{129}$.

*Proof.* Unless the observer queries $v$, which gives the first term, the tweaks and the salts are uniform and independent, since positions and keys $P$ are distinct. So are the secret keys $d + t$. An unused backup leaf's hash is then a fresh random string, unless a query contains its salt or two salts are equal. These events give the other two terms.

For quantum queries, start from the ideal wallet and change the oracles to match it. Put its tweaks and salts at the inputs that contain $v$, and its random strings at the unused leaves. Unless two salts are equal, this is the real wallet. Before the change, the observer's view is independent of $v$ and the unused salts, and a query goes to one hash only, so a measured query hits a changed input with probability at most $\lambda = N/2^{128}$. Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) bounds the difference by $2Q\sqrt{\lambda}$. ∎

For $N = 2^{20}$, the bounds reach 1 at $Q = 2^{108}$ and $2^{53}$. Once ECC spends have shown the backup leaves' hashes, a search for salts comes within two bits of them, and each salt found links one address. A 32-byte salt, for 16 WU more, would put that search out of reach.

In fact $v$ comes from the seeds, and the public keys let the observer test a guess at one. Let one device's seed be uniform among the $\kappa$-bit strings that no other device holds. Let the ideal wallet draw that device's keys and chain code at random, and change also the inputs that contain its seed or chain code. A query names the seed with probability below $2/2^\kappa$, so both bounds stand if $\kappa \ge 128$ and $N \ge 2$. A guess at a salt names the SHRINCS keys, and so one wallet, but a guess at a seed names none. Among $W$ wallets it succeeds with probability $W/2^\kappa$, as in Appendix G, so for $\kappa = 128$ it is the better guess once $W > N$.

The proposition does not cover what amounts, timing or spending coins together may reveal. Backup spends show the same keys, which marks their outputs as one wallet's, and change outputs then point to the transactions that made them. The devices keep their places in every script, so a multisig spend also shows which of them signed. The host and the cosigners know $v$, and see everything.

[`linking.py`](../scripts/backup/linking.py) tries other ways of building the leaf, against a weaker observer who sees only the chain. That observer first looks for repeated hashes. Once a backup spend shows it the static key, it tries to recompute each leaf. The table counts how many of a wallet's 50 ECC spends it links:

| Beside the static key | At first | After one backup spend |
|--------|--:|----:|
| Nothing | 50 | 50 |
| The position, as a salt | 0 | 50 |
| A hash of the ECC leaf's key, as a salt | 0 | 50 |
| The ECC leaf's key, in a hybrid | 0 | 50 |
| A second EC key derived from $v$, in a hybrid | 0 | 0 |
| A salt derived from $v$ | 0 | 0 |

The script also links all 50 through a 256-bit tweak, given the EC secret keys, and through a tweak that a 2-of-3 leaf's keys share.

## Faults

[`checks.py`](../scripts/backup/checks.py) plants the three faults in Chapter 4's table, and the multisig substitution, using our [`shrincs.py`](../scripts/shrincs/shrincs.py). It restores a 2-of-3 wallet from two seeds, tests the checks on the descriptor, and tries four more faults.

**A swapped key.** The host replaces the backup key with its own. A test spend through the backup leaf misses even this, because the host can sign it. Rebuilding the tree finds it.

**Other few-time secrets.** The device derives only its few-time secrets in its own way. Its public key is right, and its signatures are valid. But if correct software signs the same message from the same seed, a one-time key signs two values, as in [Chapter 13](../13-signing-devices.md#one-seed-pruned-in-two-ways). Of these checks, only the test vector's signature finds this.

**A glitch in key generation.** The stateless root is itself the root of a tree of 512 one-time keys ([Chapter 11](../11-shrincs.md)). Suppose that the device miscomputes one of them, once, and caches the tree to sign faster. Its code passes the test vectors, and 511 signatures in 512 are valid, but the seed will never give that root again. Only regenerating the key without the cache finds this reliably.

**The wrong shape.** A wallet that keeps a real stateful root may be restored with a different shape for the stateful mode's tree, and so a different root, as [onedigitmoney describes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64). Even its stateless signatures are then invalid, because they sign the stateful root along with the message. But they need only that root's value. Copying it from the descriptor makes them valid again, so these coins can be rescued. The recovery tool must waive SHRINCS's rule that an imported key equal the regenerated one.

## A backup that signs statefully

Some outputs need a small backup spend, such as the fee reserve of [Chapter 9](../09-channel.md). Their device must be sure that no other device with the same seed has used its one-time keys. [Jonas Nick's method](https://delvingbitcoin.org/t/2158/21) is for each device to draw a random identifier and hash it into the key. The identifier must then be backed up, along with the shape of the stateful mode's tree. The state is never backed up or copied, and a device restored from the rest signs statelessly.

---

[Contents](../README.md#contents)
