# 2. Disabling without confiscation

The [proposal](01-output.md#terms) for a new output type expects every use of P-521 to come with a SHRINCS backup, so that Bitcoin has ["the option to disable the P-521 leaves without confiscation"](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338). In practice this means [at least one PQC leaf](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/5) in each output. Disabling could come from a later soft fork, or from the *Tripwire*, a consensus rule that fires if someone solves a public challenge.

Is one PQC leaf enough? For a single owner it is, fees aside. A contract needs more, and this chapter says what. We treat all signatures as unforgeable, to see what disabling does by itself.

## A single owner pays more

An owner with a working backup leaf has nothing to do, and signs with SHRINCS the next time that they spend. Whether wallets will have that leaf is the subject of [Chapter 3](03-tripwire.md), and whether it will work is that of [Chapter 4](04-backup.md).

The owner does pay a higher fee. A stateless input weighs [15 times](scripts/block_space.py) as much as a P-521 one, so a coin that cost 100 satoshis to spend now costs 1,500. At that fee rate, coins between those two values are no longer worth spending, as [erickcestari points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/177). [Chapter 8](08-block-space.md) compares ways to lower the cost.

## A signature belongs to one leaf

With one PQC leaf, someone can still spend an output. In a contract, it matters who. Making the two kinds of leaf say the same thing is left to users, as [Pieter Wuille](https://delvingbitcoin.org/t/3288/1) and [0300dbdd1b](https://delvingbitcoin.org/t/3527/1) both point out. And even two leaves that say the same thing can be too little.

Alice and Bob open a *payment channel* by putting coins in an output that needs both their signatures. They are careful, and write this rule twice, in an ECC leaf and in a PQC leaf.

To pay each other, they sign a transaction that splits the coins by their new balances, and keep it unpublished. This is a *commitment*. Holding Bob's signature on it, Alice can leave the channel at any time without Bob's help.

But a signature is valid only for the leaf that it was made for. Suppose that Bob signed only for the ECC leaf. If that leaf is disabled, Alice's way out goes with it. The PQC leaf needs a new signature, and Bob can refuse to give one.

![One channel output, drawn twice, with a disabled ECC leaf and a working PQC leaf. On the left, Alice holds Bob's signature only for the ECC leaf, and cannot leave alone. On the right, Alice holds one for each leaf, and can.](figures/cover.svg)

That freezes the money until Bob agrees. In some contracts nobody is left to agree. The signers of a [BitVM2 bridge](https://eprint.iacr.org/2025/1158), for example, sign the permitted spends in advance and then delete their keys. If such a bridge used the new output and signed only for ECC leaves, disabling would freeze its deposits for good.

Disabling can also hand money to the wrong party, since a commitment's own outputs have leaves too:

- Bob could cheat by publishing an old commitment with a better balance. So Bob's share is locked for a while after publication, and Bob gives Alice a secret for each commitment that they replace. The secret lets Alice take that share as a *penalty*. If the penalty is only in an ECC leaf, cheating goes unpunished.
- A payment in progress goes to the receiver on showing a hash preimage, or back to the sender after a deadline. If only the refund has a PQC leaf, the sender takes the payment back.

## The cover condition

Each of these hypothetical contracts has a PQC leaf in every output. What they lack is the following, which we suggest that the proposal state as its expectation of contracts:

> **Cover condition.** Whenever a party relies on a transaction confirming through an ECC leaf, that party can also complete the same transaction through a PQC leaf, unaided and without giving others any new ability to spend.

"Unaided" is what Alice was missing. Bob must sign each commitment for the PQC leaf, in advance, as both parties do in the [hybrid channels](https://delvingbitcoin.org/t/hybrid-post-quantum-lightning-channels/3575) that roasbeef designed. So unlike a single owner, a channel cannot leave its backup keys idle. They sign at every update, even if none of those signatures is ever published. [Chapter 9](09-channel.md) builds a channel that does this cheaply.

"The same transaction" keeps the rest of the contract intact. A transaction's identifier does not depend on which leaf it uses, so anything already signed that spends its outputs stays valid.

The same transaction also has the same fee. With stateless signatures it can weigh 15 times as much, and that fee may no longer get it confirmed. So the party needs a way to pay more, such as attaching a second transaction that pays for both.

The last clause keeps the PQC route from opening a hole of its own, for example by revealing a payment's preimage where the ECC route would not. It must hold for all such transactions together. Two PQC spends from the same one-time key are each harmless, but together they let others forge.

In our [model](appendices/a-channel.md#the-model-check) of a channel, breaking any one clause freezes or loses money, even with notice, if the channel stays open. With enough notice, and under the conditions of the next section, closing as soon as disabling is announced rescues an uncovered commitment. It does not rescue an uncovered penalty or payment.

## Spends in flight

Timing can still go wrong. Bob cheats with an old commitment, and Alice has until a deadline to take Bob's share as the penalty. Alice sends that spend through an ECC leaf, and just before it would confirm, the leaf is disabled. Alice sends it again through the PQC leaf, but the wait for confirmation starts over, and the deadline may come first.

Say that a transaction confirms within $\Delta$ blocks, through either kind of leaf, counting any wait to be sure of the chain. Then Alice loses at most $\Delta$ blocks. So take a contract that meets the cover condition and is safe while nothing is disabled, with its PQC leaves and the signatures for them in place. Disabling itself causes no loss, beyond fees, in either of two cases:

- every deadline has $\Delta$ blocks to spare, or
- the parties get $\Delta$ blocks' *notice*, in which the spends already sent can confirm, and new ones go through PQC leaves.

[Appendix A](appendices/a-channel.md) has the proof, which depends on how nodes relay transactions. Because two witnesses for one identifier [cannot replace each other](https://github.com/bitcoin/bitcoin/blob/master/doc/policy/packages.md) in Bitcoin Core, nodes must drop an ECC spend once it is no longer mined. If they stop relaying ECC spends while these are still valid, those blocks [add to the time to spare](appendices/b-tripwire.md#how-much-notice-a-delay-gives).

Notice asks for two things more. No one else may be able to make the ECC spend, or, by the same rule, they could send it late and shut out the PQC one. And nodes must not let Bob outbid Alice's PQC spend at the last moment with a conflicting one that uses an ECC leaf, if only to pay its fee. Bob's spend would then die, and Alice's wait would start over.

A contract that cannot be sure of notice, and of these conditions, needs the time to spare. Whether the Tripwire would give notice depends on rules that the proposal does not settle ([Chapter 3](03-tripwire.md)).

## Large groups are an open problem

In an ECC leaf with [Schnorr signatures](07-rules.md#schnorr-or-ecdsa), a group of any size can sign as one key, without any member knowing its secret. SHRINCS has no such joint keys, as [ZmnSCPxj notes](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/68). The threshold scheme of [Boneh et al.](https://eprint.iacr.org/2026/2142) comes close, but has no efficient way for the members to make the key together. Joint signing is built in [note 000006](../000006-faest/README.md#potluck) for a changed FAEST, in [note 000008](../000008-threshold-mpc-in-the-head/README.md) for MQOM and SDitH, and in [note 000012](../000012-pq-zcash/notes/signing/threshold-walk-signatures.md) for a hash-based scheme whose signers keep a record. None of them builds it for SHRINCS, and all need an honest majority in their preparation.

So the group's PQC leaf lists the members' keys, and each signer adds 600 WU or more, and 5,800 if stateless. Beyond 68 stateless signers, the spend is [too heavy for nodes to relay](scripts/block_space.py). If a second transaction pays its fee under the rules of BIP 431, as in [Chapter 9](09-channel.md#a-stateless-input-cannot-pay-the-fee), nodes allow only a tenth of that weight, or six signers. A group should weigh its backup spend before it deposits anything.

This bears hardest on protocols like Ark, as [shinobi observes](https://delvingbitcoin.org/t/3485/84). There a large group shares one output, which goes to an operator after a deadline. Members can leave before then, by exits that they all sign in advance. Without cover for those exits, disabling could leave only the operator able to spend. Even with cover, notice is not enough here under Bitcoin Core's rule. Any member can send the ECC version of an exit late, and so shut out the PQC one until ECC spends are dropped. The deadlines need the time to spare.

A *covenant*, a script that fixes the transaction that spends it, would cover the exits with no signatures, but the proposal has none. A cheap cover that it does allow is to sign the exits also with a hybrid of the group's EC key and one party's SHRINCS key, much like a policy that [SomberNight](https://delvingbitcoin.org/t/3288/15) asks for. For a group of any size, such an input weighs [1,000 WU](scripts/weights.py) with the smallest stateful signature, or 6,200 with a stateless one. But to spend alone, the holder of that SHRINCS key then lacks only the EC signature, even after disabling. The leaf should also [fix the signature's length](appendices/d-hybrids.md#bounding-the-size-in-script), or that party can make an exit heavier.

---

[Contents](README.md#contents) · Next: [The Tripwire](03-tripwire.md)
