# 9. A payment channel

A Lightning-style channel can meet the [cover condition](02-disabling.md#the-cover-condition) for the [disabling](01-output.md#terms) of ECC leaves in two ways. Unilateral spends by either party may be in both kinds of leaf, as in [roasbeef's design](https://delvingbitcoin.org/t/hybrid-post-quantum-lightning-channels/3575), or only in PQC leaves. We describe the second, which is simpler. It shares much with that design, namely penalties based on hash preimages, zero-fee commitments, and stateless signing for a node that has lost its data.

Either way, the channel needs a great many SHRINCS signatures. The design by roasbeef keeps them small by signing statefully. We keep most of them small, with no state to lose, by deriving a one-time key from the very transaction that it will sign.

## Many signatures per update

Each time the balances change, Bob signs a new commitment, the transaction with which Alice can leave, and Alice does the same for Bob. A commitment has an extra output for each payment still in progress, called an *HTLC* (hashed-timelock contract). For each HTLC, Bob also signs the transaction with which Alice would collect it. With ten payments in progress, Bob sends eleven signatures per update.

The SHRINCS specification says that busy channels can sign statelessly, and its signature limit is ample for that. Eleven stateless signatures, however, already fill the [65 kB](https://github.com/lightning/bolts/blob/master/08-transport.md) of a Lightning message.

Stateful signatures can be a tenth the size. They would spend one-time keys quickly, though, and a wallet restored from an old copy of its data would use some of them twice.

## Derive the key from what it will sign

An HTLC output is created afresh in every commitment, so it can name a fresh public key. And when Bob chooses that key, it is already settled what the key will sign. So let Bob derive a one-time key from a long-term secret and the transaction itself. A different transaction then gets a different key, and there is nothing to count.

As it stands, this is circular. The transaction refers to the commitment by its hash, and the commitment contains the key. Bob breaks the circle by leaving blanks:

1. Write out the commitment and the transactions that collect its HTLCs. Leave blanks for the one-time keys, and for everything computed from them. Add the rules for filling them, and call this the *template*.
2. Derive each HTLC's key from the secret, the template and the HTLC's place in the template.
3. Fill in the blanks, and sign deterministically.

The template determines the keys, and so determines everything that they sign. Suppose that Bob restores an old copy. If a template comes up again, Bob repeats the same signatures, which is harmless. If it differs in any way, so do all its keys. The one-time keys [inside the stateless mode](11-shrincs.md#the-stateless-mode) are safe for the same reason: each has only one thing that it could ever sign.

To a verifier, the result is an ordinary stateful signature of the smallest size, 548 bytes. A Lightning message now holds about 100 HTLCs, up from ten.

These keys never sign statelessly, which lets Bob put a constant in place of their stateless root and save nearly all the work of generating them. Our signer and verifier [accept such keys](scripts/channel/one_time_key.py) unchanged, as do the specification's reference ones, but the specification's rule for valid keys needs an exception for them.

## What the channel costs

The signature on the commitment itself cannot use this trick, because its key was fixed when the channel opened. That signature, and those that a party adds when publishing a transaction, come from long-lived keys.

If those keys are stateful, with trees large enough for a million updates, a party who has to go on chain uses two to three times as much weight as in Lightning's zero-fee channels. Stateless keys have no count to protect, but give a factor of about 10 to 16. Both figures leave out any input added to pay the fee. We computed them, like the earlier message sizes, with [`costs.py`](scripts/channel/costs.py). A channel with both kinds of leaf has such costs only when it spends through the PQC ones.

## A stateless input cannot pay the fee

Nobody knows, when signing a commitment, what fee it will need. So our commitments pay none, as in newer Lightning channels. Whoever publishes one attaches a *child* transaction that pays for both, from coins held in reserve.

Nodes relay such a child only if it weighs at most 4,000 WU. That cap, from Gloria Zhao's [BIP 431](https://github.com/bitcoin/bips/blob/master/bip-0431.mediawiki), binds transactions that opt in to its rules, as these commitments do. It makes it hard for an opponent to hold the commitment up with a large child that is costly to replace. A stateless input alone weighs [about 6,000 WU](scripts/weights.py), and so exceeds it, as roasbeef also notes.

Unless the cap rises, the reserve's PQC leaf needs a stateful key, even if the channel's own keys are stateless.

## Checking the channel

We searched every run of a small model of the channel, with ideal signatures, four updates, no fees, and confirmation within $\Delta$ = 2, 3 or 4 blocks. An honest party never loses money, with or without notice, if its timeouts have $\Delta - 1$ blocks to spare and nodes evict ECC spends at the cutoff. That is one block less than [Chapter 2](02-disabling.md#spends-in-flight) asks, whose bound has [a block to spare](appendices/a-channel.md#the-cover-condition-suffices).

The spare blocks are needed although the unilateral spends are all in PQC leaves. Just before the cutoff, the peer can outbid a pending transaction with a conflicting one whose fee comes from an ECC leaf. If nodes never allow that, the tightest timeouts pass. Disabling can then interrupt only a cooperative close made through an optional ECC leaf, and the party leaves by its commitment.

The version with both kinds of leaf, in which parties prefer the ECC ones, passes with the same time to spare, or with notice if nodes do not allow such outbidding. It fails if nodes hold ECC spends without mining them. [Appendix A](appendices/a-channel.md#the-channel) specifies the channel and the model.

---

[Contents](README.md#contents) · Next: [One signature for many inputs](10-shared-signatures.md)
