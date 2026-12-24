# Appendix A. The cover condition and the channel

This appendix proves that the cover condition of [Chapter 2](../02-disabling.md) suffices when ECC leaves are disabled, and then specifies the channel of [Chapter 9](../09-channel.md). Chapter 1 [lists the terms](../01-output.md#terms). For a chain without reorganizations, the proposition also has [a proof in Lean](../lean/README.md), under the conditions on nodes and witnesses that follow it.

## The cover condition suffices

To isolate the effect of disabling, treat all cryptography as ideal. One party is honest. The adversary controls the others, knows all scripts and orders all transactions. Heights are those of the final chain, and payouts are counted before fees.

**Transactions.** A protocol names the transactions that the party *relies on*, along with the inputs that pay their fees. If one of them spends from a transaction that is not yet in a block, the party relies on that ancestor too, from no later. A witness counts as PQC only if the inputs that pay the fee use PQC leaves too. Assume that the party may raise a fee at will, and without changing the identifier (txid) of a transaction that has pre-signed descendants, as a child can.

**Delays.** Each such transaction is called for by an event at some height $e$. It *takes* $d$ blocks if it, or one that conflicts with it or with an ancestor, is in a block by height $e + d$. The protocol's guarantee may assume that these transactions, and no others, take $\Delta$ blocks. So $\Delta$ includes the wait for the event to be final, and the time to react.

**Disabling.** Disabling is announced at a height $a$, and the party knows of it when it answers an event at that height or above. ECC spends are relayed and mined up to a height $c \ge a$, the last before the *cutoff*, so the notice is $c - a$ blocks. If nodes stop relaying ECC witnesses early, count that as the cutoff. The adversary may then still mine ECC spends above $c$ while they are valid.

**Nodes.** Assume that once block $c$ is mined, nodes relay a transaction's PQC witness ([Appendix B](b-tripwire.md#what-nodes-must-track)), and that delays under disabling are as follows.

- A transaction still takes $\Delta$ blocks if the party first sends it with a PQC witness, or with an ECC witness and $e + \Delta \le c$. The exceptions are a transaction that nodes drop at the cutoff along with an ancestor's ECC witness, and one that was outbid by a conflicting ECC spend which is dropped there.
- If the party answers block $c$, as it would an event, by sending a transaction again with a PQC witness, and its pending ancestors likewise, then it, or a conflicting one, is in a block by $c + \Delta$. Where relay stops early, this assumes that no block above $c$ holds the ECC witness and is replaced after the party has answered.

Nodes *shield* PQC spends at a height if they let no ECC spend have the place of a conflicting PQC one. Here a spend counts as ECC if it, a pending ancestor or a child that pays for it uses an ECC leaf.

**The condition.** Call a run *switched* if the party sends some of these transactions with a PQC witness, in place of the ECC one or after it. The cover condition asks two things. The party can make all these witnesses unaided. And without disabling, whatever the delays, every switched run has the same events, transactions and heights as some run that is not switched.

The second part holds if, over a whole run, no PQC witness reveals a preimage that the ECC one hides and the adversary lacks, no one-time key signs two messages, no stateful key runs out, and the party's own signatures in these witnesses cover the whole transaction. For then put the ECC witnesses back. Txids do not change, so pre-signed descendants stay valid. The adversary's spends remain possible: it learned no further preimage, each of the party's signatures completes only the transaction that carried it, and the other signatures were its own.

**Proposition.** Suppose that a protocol meets the cover condition and, with its PQC leaves and pre-signatures in place, guarantees the party some payout when ECC leaves are never disabled. Then it does so under disabling at any height with $\Delta$ blocks' notice in which nodes shield PQC spends. With less notice or none, or without the shield, it does so if the guarantee allows $2\Delta$ blocks for the transactions pending at any one height.

*Proof.* With $\Delta$ blocks' notice, the party answers events at height $a$ or above with PQC witnesses, which the nodes shield. Earlier events have $e + \Delta \le c$, so every transaction takes $\Delta$ blocks.

Otherwise the party answers events at height $c$ or above with PQC witnesses, and sends again, with a PQC witness, whatever is pending at $c$. A transaction that was pending had $e < c < e + \Delta$, and is in a block by $c + \Delta < e + 2\Delta$. Every other one takes $\Delta$ blocks. In both cases an ancestor is called for no later than its descendant, so by induction it is in a block by $c$ or is sent with a PQC witness no later than the descendant.

Disabling only removes spends, so either run is also a switched run without disabling. By the cover condition, a run that is not switched has the same payouts and delays, and the guarantee applies to it. ∎

Both cases have a block to spare: a notice of $\Delta - 1$ blocks suffices, and so does an *allowance* of $2\Delta - 1$ blocks for the pending transactions. Under the [rule of Appendix B](b-tripwire.md#how-much-notice-a-delay-gives), which fires at height $t$, has delay $D$ and stops relay $m < D$ blocks early, a party that answers only final events has $a = t$ and $c = t + D - m - 1$, so $D - m \ge \Delta$ gives enough notice. With less, one of those $m$ blocks may hold the ECC witness and later be replaced. That puts off the second send by up to $m$ blocks, so the allowance under this rule is $2\Delta + m - 1$.

### Two witnesses for one transaction

The bounds depend on how nodes treat two witnesses for one txid. In Bitcoin Core these [cannot replace each other](https://github.com/bitcoin/bitcoin/blob/master/doc/policy/packages.md), and a transaction that is pre-signed in full, such as a commitment, cannot change its txid. Nodes must therefore evict ECC spends at the cutoff. Any time for which they hold one without mining it adds to the delay.

If others can make the ECC witness too, as in a group that signs its exits jointly, they could send it late in the notice and shut the PQC one out until the cutoff. Such a protocol needs the allowance of $2\Delta$, unless nodes let a PQC witness replace an ECC one.

With replacement, notice and allowance add up. The party sends again at $a$, so with $n$ blocks' notice a transaction with $e < a < e + \Delta - n$ is in a block by $a + \Delta \le e + 2\Delta - 1 - n$. An allowance of $\Delta + k$ then suffices if $n + k \ge \Delta - 1$. Replacement helps, here and in the case above, only under two conditions:

- The party alone can make the PQC witness. Otherwise another could replace the ECC one late and so restart the wait, however long the notice.
- No block that is later replaced holds the ECC witness. Such a block can hide from the party that its spend is missing until the last block in which ECC spends are valid is final, and the allowance for no notice is needed again ([`rule.py`](../scripts/tripwire/rule.py)).

### Conflicting transactions

Nodes hold one of two conflicting transactions; the other can outbid it. While nothing is disabled, $\Delta$ covers that contest, because the winner is mined. But the adversary can outbid the party in answer to block $c - 1$ with an ECC spend that block $c$ omits. Nodes evict it at the cutoff, and the party's wait starts over. The ECC leaf need not belong to the protocol, since an added input, a pending ancestor or a child that pays the fee will do.

So notice of any length, alone or added to an allowance, needs the shield. The allowance of $2\Delta - 1$ does not, unless nodes replace witnesses and another can make the PQC one, for then the two restarts add up. The shield is a condition on the outcome, and we give no relay rule for it. Such a rule must keep an ECC spend from replacing a PQC one, and must also make one that arrived first give way.

### Further remarks

The bound $\Delta$ is hardest to keep just after the cutoff, when many parties send larger witnesses at once. Before fee inputs, a block holds about 2,200 of our HTLC claims with stateful keys and 580 with stateless ones, against 5,700 today ([`costs.py`](../scripts/channel/costs.py)).

The protocol must be safe with its PQC pre-signatures in place. This excludes covering an adaptor signature, which can be completed only with a secret, by a plain SHRINCS signature. That would make a conditional spend unconditional.

## The channel

Each commitment has a *holder*, who can broadcast it, and a *peer*, who pre-signs it. Each party uses three kinds of SHRINCS key in a channel:

- $U$, a long-lived key, pre-signs the other party's commitments.
- $K$, a long-lived key, signs at broadcast.
- $E$, a derived one-time key, pre-signs the *HTLC transaction* with which the other party collects one HTLC.

The holder revokes an old commitment by revealing a hash preimage $s$, as in the early Lightning design that [McCorry, Möser, Shahandashti and Hao](https://eprint.iacr.org/2016/408) describe. An HTLC's payment preimage is $p$. Each commitment has its own $s$, which earlier ones do not reveal. The peer checks a revealed $s$ against its hash, and keeps it, with what it needs to rebuild that commitment's scripts, for as long as the penalty may be needed.

The table lists the PQC leaves of the channel's funding output and of a commitment's outputs. Primes mark the peer's keys, and a leaf needs all its listed items. The leaves with $s$ are the penalties. A leaf with $p$ or $s$ also checks that the preimage has 32 bytes, so that a $p$ revealed on chain also claims the payment in the route's other channels. A party that is sent $p$ or $s$ off chain checks its length as well as its hash, since no leaf accepts another length.

| Output | Holder's leaf | Peer's leaves |
|----|---|----|
| Funding | $U'$, $K$ | The mirror image |
| Holder's balance | $K$, delay | $K'$, $s$ |
| Peer's balance | | $K'$ |
| HTLC from holder | $E'$, $K$, expiry | $K'$, $p$; or $K'$, $s$ |
| HTLC to holder | $E'$, $K$, $p$ | $K'$, expiry; or $K'$, $s$ |

An HTLC transaction pays the HTLC's whole value to the holder's balance script, so its output is subject to the same delay and penalty. The key $E'$ signs it with `SINGLE|ANYONECANPAY`, so that the holder can add a PQC fee input. For an HTLC from the holder, the expiry is this transaction's locktime. Bitcoin ignores a locktime if every input has sequence number `0xffffffff`, so the input that $E'$ signs has sequence number 0. Messages follow Lightning's order, with each $E'$ sent beside its signature.

The funding output also has a leaf for cooperative closes and for *splices*, which resize the channel, with $K$ and $K'$, and may have an ECC leaf for the same purpose. The PQC leaf accepts signatures of any size, so that it works after state is lost. Parties keep their commitments until a cooperative close or a splice is final.

### Derived keys

The template $t$ is an injective encoding of the commitment, its scripts and its HTLC transactions, omitting the keys $E'$ and everything computed from them. It also names every rule by which the blanks are filled: the constant that stands for the keys' stateless root, the shape of each script tree, the order of the outputs and the sighash type. The key for the $i$-th HTLC in the template has seed $\mathrm{PRF}(\mathit{sk}, \mathrm{SHA256}(t), i)$, where $\mathit{sk}$ is the peer's long-term secret. An output index would not do for $i$, since Lightning orders outputs by amount and then by script.

The template determines the keys, hence the txid, hence every signed message, if the context string is fixed. Barring a collision, each key signs one message. Signing must also be deterministic, and SHRINCS's stateful signing is. In [`one_time_key.py`](../scripts/channel/one_time_key.py), leaving any one of 20 fields out of the template makes every key sign a second message.

The bound of [Appendix G](g-many-keys.md#the-theorem) extends to these keys, if their constant root is fixed in advance. Take the PRF, whose 48 bytes are a key's three seeds, and the hash of $t$ to be further random oracles. Let each of $W$ parties have a uniform 256-bit $\mathit{sk}$, used for nothing else, and let $q$, the number of queries, also count the parties' hashes of templates. Giving fresh answers to PRF inputs that use one of these secrets costs $qW/2^{256}$, plus $W^2/2^{257}$ for two equal secrets, and makes the seeds independent and uniform, so that they may be drawn in advance. Two templates collide with probability at most $q^2/2^{257}$, and two of $N$ derived keys share a public seed with probability at most $N^2/2^{129}$, about $2^{-76}$ for a million commitments of 100 HTLCs each. Otherwise the theorem of Appendix G applies. Its classical bound is $q(\sigma + \varepsilon)$, in that appendix's notation, here with $\sigma = 0$ and $\varepsilon = 2^{-127}$ for any $N$, since no stateless digest is usable. With quantum queries, the first step moves the square root of the forgery probability by at most $2q\sqrt{W/2^{256}}$, and the collision has probability $O(q^3/2^{256})$, by Theorem 3.1 of [Zhandry](https://arxiv.org/abs/1312.1027). Whoever steals $\mathit{sk}$ has all of that party's derived keys.

Each key has the smallest stateful tree, with two one-time keys, of which it uses the first. Its stateless root is a constant, which gives up the stateless fallback and, by the count in `one_time_key.py`, cuts key generation from about 300,000 hashes to 1,000. Our signer and verifier accept such keys, as do the reference ones. They need the exception to the specification's rule for valid keys that [Appendix I](i-signing-devices.md#constant-roots) describes.

Only one party per transaction can derive keys this way, since $t$ contains everyone else's. Deterministic nonces for Schnorr multi-signatures meet a like circularity. [Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057) describe it, and remove it by having each signer prove in zero knowledge that its nonce was derived correctly.

### Stateful keys

A channel must already keep state, so stateful keys may suit it, as [Kudinov and Nick](https://eprint.iacr.org/2025/2203) observe. [Mateos](https://eprint.iacr.org/2026/374) also proposes them for channels. A [design by roasbeef](https://delvingbitcoin.org/t/hybrid-post-quantum-lightning-channels/3575) signs its updates with them and, like ours, reserves one-time keys for going on chain.

We use balanced trees, with $2^{20}$ one-time keys for $U$ and $2^8$ for $K$. Generating $U$ costs about 550 million hashes, and its tree needs 32 MiB of storage. The channel must be closed or given new keys before $U$ runs out. Closing with 100 HTLCs uses 202 keys from $K$, before any fee bump. If these run short, all but the commitment can be signed statelessly. These figures come from [`costs.py`](../scripts/channel/costs.py).

They are for a party that stays online to sign its penalties. With the leaves above, a party that leaves them to a third party must sign in advance under $K$ for each output to be taken from each revoked commitment. It then signs those statelessly, or makes the tree of $K$ at least as large as that of $U$, which in a balanced tree adds at least 194 bytes to every signature.

Reusing the state of $U$ off chain exposes one channel to one peer. $K$ and the keys of fee inputs sign in public, so reusing their state lets anyone forge. Two rules protect the state:

- The state of $U$, of $K$ and of the fee inputs' keys is written to rollback-resistant storage before a signature is sent. Reconnection resends the stored signature, and each fee bump takes new one-time keys. The commitment number, which roasbeef's turn-based design uses as the index, can serve as the state of $U$ under the same rule, but only if each funding transaction has its own $U$, because a splice signs two commitments with one number.
- A wallet restored from an old copy of its data signs only statelessly. It can close cooperatively and sweep its balance, but it signs no commitments and cannot leave alone. It waits for its peer to close. It cannot take the penalty on commitments revoked since that copy was made. Nor can it claim or refund the HTLCs of a commitment made since then, whose scripts it cannot rebuild unaided. Even with a stateless $K$, it must not publish the commitment in that copy, which may be revoked.

A third rule protects the fee rate. Either party could re-sign a transaction with a larger signature, adding 1,000–1,300 virtual bytes (vB, of 4 WU each). So each leaf with a pre-signature checks that signature's exact length with `OP_SIZE`, as in [Appendix D](d-hybrids.md#bounding-the-size-in-script). In the funding output, those leaves also check the length of the holder's signature. A stateless signature would fail that check, so $K$ must reserve one-time keys for its commitments. A valid pre-signature of another length would fail too. So before revoking a commitment, the holder checks that every pre-signature for the new one is valid for the agreed sighash type and has the length that its leaf checks. Otherwise the peer could leave the holder with no way out.

### Costs

These figures come from [`costs.py`](../scripts/channel/costs.py). Those in the table omit fee inputs and assume that a stateful signer stores its tree. Lightning today is the zero-fee commitment of [BOLT 3](https://github.com/lightning/bolts/blob/master/03-transactions.md), with the penalty of [BOLT 5](https://github.com/lightning/bolts/blob/master/05-onchain.md). HTLCs use derived keys in both of our columns.

| | Lightning today | $U$ and $K$ stateful | $U$ and $K$ stateless |
|------|---:|---:|---:|
| Signature message, 10 HTLCs (kB) | 0.7 | 7 | 12 |
| Work to sign it (hashes) | | $10^4$ | $2 \times 10^6$ |
| Unilateral close (vB) | 190 | 580 | 3,100 |
| Pre-signed HTLC claim (vB) | 180 | 450 | 1,700 |
| Penalty (vB) | 140 | 300 | 1,600 |

Commitments pay no fee, and opt in to the rules of BIP 431, which caps them at 10,000 vB, or 219 HTLCs with stateful keys and 160 with stateless ones. Each has a keyless *anchor* output, which a fee-paying child spends together with a stateful PQC input. The BIP caps that child at 1,000 vB (4,000 WU), which leaves about 3,370 bytes for its signature, against 5,777 for a stateless one. Since it admits no second unconfirmed child, HTLC transactions are called for once the commitment is in a block.

## The model check

[`model_check.py`](../scripts/channel/model_check.py) searches all runs with one honest party, one HTLC each way and four sequential updates. To keep the search small, $\Delta$ is 2, 3 or 4. The other party opens with 0, 1 or 2 coins, and the HTLCs expire together. Four of the passing cases below are also run with expiries spaced $2\Delta$ blocks apart. A case passes only if the honest party loses nothing and the other party gets nothing from publishing a revoked commitment.

The model ignores fees, signature sizes, reorganizations and forgery. It makes the cooperative close through an optional ECC leaf, in place of the PQC leaf above, so that disabling can interrupt it.

The honest party routes payments. It pays in another channel to learn the incoming HTLC's preimage, and is paid in another, *upstream*, for the outgoing one's. The model has three timeouts. The delay is $\Delta + 1$ blocks. An incoming HTLC expires $2\Delta + 1$ blocks after the last height at which the party pays for its preimage. An outgoing HTLC's preimage is good upstream for $2\Delta$ blocks after its expiry. An expiry is the first height at which a block may contain the spend.

The party answers every block and takes a penalty wherever it can. It publishes its commitment if an outgoing HTLC is pending at its expiry, if an incoming one is pending at that last height with its preimage known, and in any case once both have expired. It closes cooperatively only with no HTLC pending, and makes no update after signing that close. It also keeps four rules:

- It publishes only the latest commitment that its peer has signed.
- It makes no update after deciding to publish.
- It forwards an HTLC only once both parties have signed commitments with it and revoked those without it.
- It fails an HTLC upstream only once both parties have removed it in the same way.

We search this channel and also a version with an ECC copy of every path, in which the parties prefer the copies. The table states what each needs so that the honest party loses nothing at any disabling height. Here and below, nodes shield PQC spends at every height unless we say otherwise. *Slack* is the number of blocks by which all timeouts are longer than above.

| Version | Nodes | What suffices |
|---|---|---|
| PQC leaves only | shield | no notice and no slack |
| ECC copies | shield, and evict ECC spends at the cutoff | $\Delta - 1$ blocks of notice, or of slack |
| ECC copies | shield, and let PQC witnesses replace ECC ones | notice and slack that add up to $\Delta - 1$ |
| ECC copies | shield, and drop ECC spends at the announcement, which makes that the cutoff | $\Delta - 1$ blocks of slack |
| Both | do not shield, and evict or replace | $\Delta - 1$ blocks of slack, at every notice from 0 to $\Delta + 1$ blocks |

In the last four rows less is not enough. The version with ECC copies passes precisely where the proposition and its remarks say. With less than $\Delta - 1$ blocks' notice, the first row needs a shield that is in place before the announcement. Without the shield, the peer can outbid the party's commitment with its own, or the party's child with another on the anchor, and pay the fee through an ECC leaf. If nodes hold ECC spends without mining them, the version with ECC copies fails with $\Delta$ blocks of both notice and slack; without the shield, the channel with only PQC leaves fails too.

In the version with ECC copies, the leaves with $K'$ and $p$ also need a relative lock of one block, which an input with sequence number 0 fails. Otherwise the peer can complete the holder's own HTLC transaction through them, with the signature copied from its fee input, and the holder is not the sole maker of either witness. Without the lock, the slack must be $\Delta - 1$ despite $\Delta$ blocks' notice, because the party in the model reads preimages only from blocks. If nodes also replace witnesses and do not shield, then at $\Delta - 1$ blocks' notice even that is too little, while $2\Delta - 2$ passes.

The search finds losses in weakened channels:

- Putting the commitments, the penalties or the receiver's HTLC claims in ECC leaves alone gives the three failures of Chapter 2, even with $\Delta$ blocks' notice. With that notice, a party that closes through the ECC leaf at the announcement escapes the first but not the other two.
- With $\Delta$ blocks of both notice and slack, the version with ECC copies fails if its PQC commitment has another txid or reveals the revocation secret, or if its PQC spends share a one-time key. Closing at the announcement escapes the first two of these flaws.
- That version also loses if, with no notice, the party does not resend disabled spends or, with no slack, keeps sending ECC spends during the notice.
- Deleting any of the 21 items in the table of leaves allows an attack. So does shortening any one timeout by a block, or breaking any of the honest party's four rules.

A separate search, [`key_reuse.py`](../scripts/channel/key_reuse.py), runs over crashes, splices and unnoticed rollbacks of storage. Under the first rule that protects the state, only a rollback makes $U$ or $K$ reuse a one-time key, which is why their storage must resist them.

---

[Contents](../README.md#contents)
