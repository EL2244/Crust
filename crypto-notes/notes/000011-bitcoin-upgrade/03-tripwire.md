# 3. The Tripwire

The [proposal](01-output.md#terms) says that wallets must give every output a backup, a post-quantum (PQC) leaf kept in reserve next to the everyday elliptic-curve (ECC) one. Nodes cannot check this, because an unused leaf is only a hash to them. So the authors add a rule that makes the omission risky.

The rule names a P-521 public key that was made by hashing, and not from a secret. If a transaction ever [spends from that key](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/186), the *Tripwire* fires, and all ECC leaves are disabled. An output that has only ECC leaves is then frozen.

The authors offer this as "a game-theoretical mechanism", not as a defense. They do not count on its firing, and mean any disabling to [come from a soft fork](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/3). The Tripwire is there to leave no doubt that wallets must be ready for one.

[Pieter Wuille](https://delvingbitcoin.org/t/3485/1) gives such a fork two aims: it should confiscate nothing, and afterward Bitcoin as a whole should no longer depend on P-521. The threat of freezing serves the first aim. But a wallet can escape that threat, cheaply, without serving the second.

## A wallet can opt out

The trick is Luke Childs's, as [jkczyz reports](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/204). Beside the ECC leaf, put a PQC leaf whose key is a hybrid of an EC key and a SHRINCS key, both of which must sign, and publish the SHRINCS secret. Anyone can make that part of the signature, so only the EC part counts. Yet the leaf is permanent, since disabling removes only ECC leaves. Call it an *opt-out leaf*.

![Two outputs whose ECC leaves are disabled. The first has a backup leaf, and its SHRINCS secret spends. The second has a hybrid with a published SHRINCS secret, so its EC secret still spends.](figures/opt-out.svg)

A spend through it carries a pointless key and signature, about 600 bytes, which looks like a deterrent. But a wallet's developer will compare it with the backup leaf whose place it takes:

| Beside the ECC leaf | Input before disabling (WU) | Input after disabling (WU) | Secret that then spends |
|-----|---:|---:|---|
| Nothing | 370 | Frozen | |
| Backup leaf, signed statelessly | 402 | 6,031 | SHRINCS |
| Backup leaf, signed statefully | 402 | 802 | SHRINCS |
| Opt-out leaf | 402 | 1,001 | EC |

Until disabling, the opt-out costs exactly what a backup does. Afterward it weighs a sixth as much as a stateless backup, and [achow101 expects](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/113) wallets that restore from a seed phrase to be limited to that kind. As Childs notes, the published key can always sign statefully, since it has nothing to lose by reusing state.

The opt-out is also less work. The SHRINCS key is a constant in the wallet's code, so there is no secret to generate or restore. The signing device never needs SHRINCS, because any computer can add that part later.

## What the Tripwire still does

An owner who wants to stop depending on the EC key has every reason to make a real backup. The threat is [meant for the developer](https://delvingbitcoin.org/t/3485/3) who would otherwise skip SHRINCS. [harding](https://delvingbitcoin.org/t/3485/78) and [fjahr](https://delvingbitcoin.org/t/3485/92) ask whether it would move anyone, and [Wuille answers](https://delvingbitcoin.org/t/3485/80) that some will do the work only if all must.

Suppose that the threat does move that developer. They now add a PQC leaf, so disabling confiscates nothing. But that leaf may be an opt-out. This leaves the coins on P-521 even if Bitcoin chooses to stop relying on it, which that developer was already willing to do.

For Wuille, forcing a backup is [neither possible nor the goal](https://delvingbitcoin.org/t/3485/76). The question is [what wallets will do at scale](https://delvingbitcoin.org/t/3485/9). There the Tripwire works as a default, as [Specter1 observes](https://delvingbitcoin.org/t/3485/70). That serves the second aim in part, since lasting dependence on P-521 now takes a choice, where otherwise it would take only neglect. But fees and effort both favor that choice. And nobody could tell from the chain how many had made it, because an unused opt-out leaf can be made to look like any other hash.

## The opt-out comes with the hybrid

Could the rules forbid it? The proposal has hybrids to guard against a bug in a wallet's SHRINCS code, such as one that leaks the secret. To a node, a secret published on purpose is the same as one leaked by mistake. As long as a permanent hybrid guards the unlucky wallet, it serves the one that opts out ([Appendix B](appendices/b-tripwire.md#protection-implies-the-opt-out)).

So the authors can accept the opt-out, or give something up to close it or to price it.

**To close it, make only plain SHRINCS permanent.** All hybrids move to the leaves that can be disabled. Until disabling they still guard a key that signs statefully, which is the authors' main concern. But the backup must be a separate, plain SHRINCS key, so no output with a backup can insist on an EC signature. An owner with only a hybrid is frozen, like the [cautious owner](01-output.md#why-whole-leaves-are-disabled) of Chapter 1. [Large groups](02-disabling.md#large-groups-are-an-open-problem) lose the cheap cover for their members' pre-signed exits, namely a hybrid of the group's EC key and one party's SHRINCS key.

**To price it, require hybrids to sign statelessly after disabling.** The opt-out remains, but at 6,230 WU it is no longer lighter than a backup. [Shared signatures](10-shared-signatures.md) would undercut that price, since strangers who use one published key can share one in a joint transaction. The cost falls on wallets that sign their hybrids statefully, which would pay that weight too. Disabling would also be less simple, since it would change the leaves that remain.

Either rule would have to be known from the start, since wallets must plan for it.

## What fires it

[conduition's draft](https://groups.google.com/g/bitcoindev/c/o0fF8tYMU8c) of a Tripwire has a clean trigger: any valid spend from one fixed address. That address is a Taproot one, and carrying the rule over to the proposal's output type takes care in two places.

First, a new output type can be spent without a signature until its soft fork activates. Until then, any miner could make a valid spend from the address. So only spends after activation may count.

Second, the address now stands for a tree, and any leaf of it would fire the Tripwire. So this is the one output that must have no backup. Its whole tree should be published, since an unexplained hash could hide someone's key.

## When it takes effect

The proposal does not give the *cutoff*, the first block in which ECC spends are invalid. In conduition's draft, new rules apply in the block after the firing. In a counterproposal, [erickcestari](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/122) suggests a delay, but would let nodes stop relaying ECC spends at once.

A delay keeps ECC leaves spendable for that much longer, and can give contracts the notice described in [Chapter 2](02-disabling.md). It counts as notice only while those spends are still relayed and mined. Blocks in which they are valid but not relayed add instead to the time that deadlines need to spare. A contract can prepare for the cutoff with notice or without, so what it needs from the rules is to know which.

Any cutoff, including a soft fork's, has an edge. Suppose that Alice pays Bob through an ECC leaf in the last block before it, and a *reorganization* replaces that block with one that omits the payment. Today it would simply be mined again. Here it has become invalid, with everything built on it, as [Connoravila1 notes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/221) of a similar rule.

Alice can revive the same transaction by signing it through the backup leaf. But only Alice can, so Bob should wait for more confirmations near the cutoff. And nodes must drop the old version from their pools of pending transactions, or they will [take the new one for a duplicate](https://github.com/bitcoin/bitcoin/blob/master/doc/policy/packages.md).

[Appendix B](appendices/b-tripwire.md) writes out a Tripwire rule with these details.

---

[Contents](README.md#contents) · Next: [The static backup key](04-backup.md)
