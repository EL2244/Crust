# Appendix B. The opt-out and the Tripwire's rule

This appendix makes precise the opt-out of [Chapter 3](../03-tripwire.md), and then gives a Tripwire rule for the proposed output type, in [the terms of Chapter 1](../01-output.md#terms). Signatures are ideal throughout, and every party knows the scripts.

## Protection implies the opt-out

Take an output whose owner has EC secrets $e$ and independent SHRINCS secrets $s$. Call the output *protected* at some height if the owner can spend it there, while a party with $s$ alone cannot. This is what a hybrid is for.

Say that disabling is a *restriction* if every spend that is valid with it would be valid without it. A soft fork is a restriction, and so is the proposal's Tripwire.

**Proposition.** Suppose that disabling is a restriction, that some output would stay protected without it, and that the owner can still spend that output after it, whoever else knows $s$. Then a wallet that keeps no SHRINCS secret can make an output that, after disabling, is spendable with $e$ and not by a party with none of $e$.

*Proof.* The wallet makes the same output, and publishes $s$. Validity depends only on the chain and the transaction, so the same spends are valid as before. Whoever has $e$ now has all the owner's secrets, and can spend. Whoever has none of $e$ has $s$ alone. A spend of theirs after disabling would also be valid without disabling, contrary to protection. ∎

So a design with no opt-out must drop the protection, freeze the protected outputs, or let disabling make some new spend valid. Chapter 3's first rule, that only plain SHRINCS is permanent, leaves each wallet a choice between the first two courses. The chapter's second rule, to require stateless signatures, takes none of the three, and for that reason it can only raise the price. A third rule takes the last course: leave the EC parts unchecked after disabling.

[`opt_out.py`](../scripts/tripwire/opt_out.py) tries each set of secrets against each rule, with real SHRINCS signatures and ideal EC ones. These are the secrets that spend after disabling:

| Beside the ECC leaf | As proposed, or with stateless hybrids | With only plain SHRINCS permanent | With EC parts unchecked |
|---|----|----|---|
| Nothing | Frozen | Frozen | Frozen |
| SHRINCS backup | $s$ | $s$ | $s$ |
| Hybrid backup | $e$ and $s$ | Frozen | $s$ |
| Opt-out leaf | $e$ | Frozen | None needed |

### More on the three rules

**Only plain SHRINCS permanent.** No EC check outlasts disabling, so no coin can depend on one. The proposition concerns a leak of all of $s$, whereas reusing state exposes one key. A wallet can therefore still sign statefully in a hybrid, and keep a separate, stateless key as its backup. But that backup can spend from the first day, so it bypasses any policy that needs an EC key, like that of [Chapter 1](../01-output.md#why-whole-leaves-are-disabled). A wallet can still tie its coins to an EC key by hashing $s$ from $e$, contrary to the first rule for backup keys in [Chapter 4](../04-backup.md#a-wallet-that-does-all-this). No rule sees that, but such a wallet must sign with SHRINCS like any other, and saves no weight.

**Stateless hybrids.** This rule also retires any one-time key that a hybrid's signer has reused by mistake. In exchange, it voids stateful hybrid signatures that were made in advance, so contracts could not rely on those. A group's [cheap cover for its exits](../02-disabling.md#large-groups-are-an-open-problem), a hybrid of its EC key and one party's SHRINCS key, would keep working, at six times the weight. Under the [sharing rule](f-sharing.md#effects-on-the-rest-of-bitcoin), one stateless signature serves up to 255 inputs of a transaction that use the same published key, whoever owns them, and each further input weighs 488 WU.

**Unchecked EC parts.** This rule keeps a hybrid backup's guard until disabling, and then lets anyone who knows an opt-out leaf spend through it. It must skip every EC part, or the opt-out moves to the one that remains, and it voids any policy that lives in those parts. Its main drawback is that a soft fork cannot remove a check. For a soft fork to set it off, the first rules would need a trigger that such a fork can require, such as a signal from miners. A majority of miners could then remove the checks whenever it liked.

### Rules that do not reach it

[martinus](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/171) suggests reserving one side of every tree for PQC leaves. That removes the 32 WU saved by leaving out the backup, so omission is no longer the cheapest choice. But an opt-out leaf fits there as well as a backup does.

Banning well-known SHRINCS keys fails because each wallet can publish its own. Letting anyone ban a key by signing with it fails because the wallet can hash $s$ from $e$ and leave it on its host, unpublished. That wallet must again avoid reusing state, but the rule also lets whoever finds a leaked $s$ freeze the wallet that leaked it by mistake. Asking for proof that the SHRINCS secret is known fails because it is.

### Details of the opt-out leaf

The trick works on any part. [jkczyz's post](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/204) adds that publishing the P-521 secret as well leaves only secp256k1, which the proposal [means to move off](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/186). Such an input weighs 499 WU in an ECC leaf and 1,097 in a PQC leaf.

The leaf needs its own EC key at each address, or a secret salt, to look like any other hash. If it repeats the ECC leaf's key beside a well-known SHRINCS key, observers can recompute its hash from any ECC spend.

Anyone can replace the SHRINCS part of a pending spend, and a larger part would lower the fee rate. Whoever makes the published key can rule out larger parts. Stateful signatures grow with the depth of the key's tree, so the maker gives it one level, and closes the stateless mode by putting a [constant](i-signing-devices.md#constant-roots) in place of its root. Anyone can check both from the published seed. Every signature that anyone can make then has 548 bytes, though a rule of stateless hybrids would freeze such a leaf. Another size takes a stranger about $2^{128}$ hashes. It takes a maker who picks the seed about $2^{70}$, to collide a one-time key with the root of a deeper tree ([`opt_out.py`](../scripts/tripwire/opt_out.py)). Under the sharing rule, the [record](f-sharing.md#effects-on-the-rest-of-bitcoin) that holds a shared signature and its list of sighashes can still be padded.

## A rule for the new output type

We follow [conduition's draft](https://groups.google.com/g/bitcoindev/c/o0fF8tYMU8c), with [erickcestari's](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/122) delay as a parameter $D \ge 1$. Let $H$ be the P-521 public key made by hashing a fixed string to an $x$ coordinate. A hash to a scalar would be a secret key that everyone knows.

1. The *challenge address* is the root of a two-leaf tree. Its ECC leaf is `<H> OP_CHECKSIG`, and its PQC leaf is `OP_RETURN`, which always fails.
2. A chain fires at the least height $t$ at which the new output type is enforced and a transaction spends from that address.
3. From the cutoff $t + D$ on, a spend of the new output type through an ECC leaf is invalid, whatever its script.

$H$ must be written as a plain P-521 key, since a key of [unknown type](../07-rules.md#a-key-in-the-wrong-leaf) may pass unchecked. The failing leaf is there in case the final rules demand two leaves. The draft also lets miners fire the Tripwire by signaling. The proposal does not mention that route, which [Wuille](https://delvingbitcoin.org/t/3288/8) counts as a separate mechanism.

### Why an address

Looser triggers can be fired by anyone. A script that merely contains $H$ can be satisfied by another key's signature. Even "a valid signature under $H$" is too loose if the rules ever let scripts check ECDSA on a digest of the spender's choice, since ECDSA has always relied on the verifier to do the hashing. For any $u$ and any $v \ne 0$, take $\rho = x(uG + vH)$ and $\sigma = \rho/v$, modulo the group order. Then $(\rho, \sigma)$ is valid for the digest $u\sigma$, which is zero, and so fits any length, if $u = 0$ ([`rule.py`](../scripts/tripwire/rule.py)). The draft keeps to a fixed key and to Schnorr signatures, and gives its reasons for both.

An address can also be watched without running scripts, which nodes often skip for old blocks. It does rely on the nodes' new verifier. A bug that accepted false signatures would let anyone fire the Tripwire, and patching the bug would not undo that.

### How much notice a delay gives

Suppose that a block with $r$ blocks on top of it is never replaced. A party sends an ECC spend when their chain has height $n$ and has not fired. A reorganization can bring in a firing no earlier than height $n - r + 1$, so the spend is valid at least through height $n + D - r$.

Nodes might also stop relaying ECC spends in the last $m$ blocks before the cutoff, as [Connoravila1](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/221) suggests for a similar rule. That keeps payments away from the edge, but those $m$ blocks no longer serve as notice. Here $m < D$, and $m = D - 1$ stops the relay at once.

So a contract can count on $D - r - m$ blocks' notice, if that is positive. That is enough if it is at least $\delta$, the time that a transaction needs to confirm once it is sent, under the conditions on nodes of [Appendix A](a-channel.md#the-cover-condition-suffices).

With less, a pending spend must be sent again. Say that the final chain fires at $t$. ECC spends are relayed up to height $c = t + D - m - 1$, and a spend that is caught was sent after $c - \delta$. It stays valid up to height $c + m$, and the party's chain may show it in any block up to there that is later replaced. From height $c + m + r$ on, that chain is the final one up to $c + m \ge t$, so the party sees both the firing and that its spend is missing, and sends again. So the contract needs $\delta + r + m - 1$ blocks to spare, however little the notice falls short. If no miner includes ECC spends once relay has stopped, it needs $\delta + r - 1$. [`rule.py`](../scripts/tripwire/rule.py) finds the three counts exact, the last two for $\delta \ge 2$ and $r \ge 1$.

[Appendix A](a-channel.md#the-cover-condition-suffices) counts from the event that calls for the spend. For a party that waits for events to be final, its $\Delta$ is $r + \delta$ and its notice is $D - m - 1$, so these conditions read $D - m \ge \Delta$, or $\Delta + m - 1$ blocks to spare. Two kinds of contract need the time to spare even with notice:

- One in which others can make the ECC witness too, unless nodes let a PQC witness replace an ECC one, the party alone can make the PQC one, and no replaced block holds the ECC one.
- One in which others can outbid a PQC spend with a conflicting ECC one, unless nodes shield PQC spends as that appendix defines.

### What nodes must track

The draft and [landabaso](https://delvingbitcoin.org/t/3527/8) both point to the extra bookkeeping. It has three parts.

**The firing belongs to a chain.** A reorganization can move or undo it. It shows in neither the block headers nor the set of unspent outputs, so a node that starts from a snapshot of that set, or upgrades after pruning block $t$, must also be given $t$. So must a wallet that follows only the headers.

**A cached result must not outlive the cutoff.** A node that remembers an ECC spend as valid, and does not check its height against the cutoff, would accept a block that others reject.

**A new witness must be relayed.** A transaction signed again through its backup leaf has the same identifier and fee, and in Bitcoin Core [cannot replace](https://github.com/bitcoin/bitcoin/blob/master/doc/policy/packages.md) the old version. So when they stop relaying ECC spends, and before the cutoff block is built, nodes must drop the old version and its descendants from their pools of pending transactions. Any time for which they hold it adds to the time lost. Under a soft fork, only upgraded nodes will do so. They must remember that rejection by witness, not by identifier. With one input and two outputs, a stateless signature cuts the fee rate to an eighth, so the payer or payee may have to add a fee by spending one of those outputs, which takes a PQC leaf too if it has the new type.

---

[Contents](../README.md#contents)
