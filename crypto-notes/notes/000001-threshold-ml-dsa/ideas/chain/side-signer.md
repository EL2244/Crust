# Nilas beside consensus

The design on this page is a short-lived threshold signing key that operates next to a chain's consensus. It provides a light client with one ML-DSA signature in the usual format, covering a final block and all blocks that precede it. Its starting points are [a group key beside consensus](group-key-on-a-chain.md) and [Nilas](../test-skipped/nilas.md).

A block becomes final when a quorum of validators has voted for it. A light client checks finality by reading the list of votes. A chain with 25 validators has a quorum of 17. That makes the list 17 ML-DSA-65 signatures of 3,309 bytes each, about 56 kB in total. A signer run beside consensus can send the client one signature instead, in a form that the FIPS 204 verifier checks with no modification.

The nonce is the expensive part. An ML-DSA signer repeats its attempt until the response passes the rejection test. Where a single long-term key is in use, every nonce needs to come from a multiparty computation that performs this test, and running such a computation block after block is expensive. Nilas does not run the test. Each signer generates its part of the nonce locally, and the parts add up to the nonce. As a consequence, every signature leaks slightly, and a Nilas key wears out within a few thousand messages. None of those messages can be signed unless every signer that generated the key takes part.

A chain can work within both limits. Not many signers are needed, each block's height fixes its coordinator, and the next signature picks up any block that was missed.

## Epochs and threat model

The chain has $`N = 3f + 1`$ validators, 128 at most. Validators sit on committees, and the chain passes from one committee to the next by the procedure in [the page on committees](committees-and-clients.md). An *epoch* is the period during which a committee is in office, and the block that closes an epoch is its *handover block*.

During each epoch, $`f`$ or fewer validators are *exposed*. A validator becomes exposed through corruption, through the reading or copying of its secrets, through their restoration from a backup, or by voting twice.

## Signer sets of f + 1 validators

An honest validator will not sign a header unless that validator's node considers the header final. This rule means that a signature proves finality whenever at least one honest validator took part. Nilas remains secure even if every signer but one is corrupted, and that makes $`f + 1`$ key holders sufficient. Among 25 validators this comes to 9 signers, as opposed to the 17 of a quorum.

A smaller signer set sends fewer bytes, and its key can last longer. Progress comes easily with a small set. An honest coordinator looks for a mere $`f`$ partners, which it can pick from the $`2f`$ honest validators besides itself. Spreading the key over a complete quorum would make a timely response from each and every holder necessary.

## Coordination by height

The heights congruent to $`j`$ modulo $`N`$ are the *slots* of validator $`j`$. It coordinates them under a key that it shares with its $`f`$ partners and that no other coordinator uses. No replacement is arranged for a missed slot. Every block refers to its parent by that parent's digest, and through these links the next signature covers all earlier blocks.

Each key is assigned a fixed *range* of heights, made of 448 of each validator's slots. That puts $`N`$ keys in each range, one per coordinator. Each key has a public description, its *key descriptor*, which lists the key, its signers, and conditions of use chosen by no party: the committee's domain (the same digest that votes sign), the coordinator, and the range. A client rejects any signature made under a descriptor it does not trust. The certification of descriptors comes later.

## Signing and missed rounds

Signing spans three message delays after finality. The coordinator issues a request, the signers pass the short openings of their nonces straight to one another, and each signer follows with its response. Under a key of two signers, signing finishes in two delays.

A key stops working as soon as one of its signers stops. There is no telling a slow validator from a silent cheater, which is why being late never, in itself, ends a key. When a round is late, the coordinator logs a *strike* against each missing signer and generates another key among the validators with the fewest strikes, and the late round can still go on to complete in the meantime. A reply that fails its test identifies its sender to the coordinator, which bars it for the epoch. Strikes and bars are a record the coordinator keeps for itself. They persuade no other party, and they are thrown away when the epoch ends. After links become timely, strikes, whether for lateness or for refusal, come only from cheaters, from validators that restart and from the close of a range. Signers erase a key when its range closes. That gives a cheater room to time a late reply so that an honest signer is struck there. Even then, for keys of $`f + 1`$ signers, each cheater costs a coordinator a bounded number of keys, assuming that for each key that is not late, its rounds end before its range closes. This bound is [a sketch](../../specs/side-signer.md#7-what-it-gives). In any one slot of a coordinator, a partner joins at most two new keys and four attempts, which keeps a corrupt coordinator from forcing unbounded work on honest partners.

## Certifying key descriptors

Each validator holds a *vote key*, the usual ML-DSA key it uses to sign its consensus votes. There are three ways to certify a key descriptor.

- **Signer attestations.** All $`f + 1`$ signers of the descriptor sign it, each with its vote key. A client that knows the committee can accept the descriptor on the basis of these signatures. It must still learn each committee from the one before it, though, through lists of votes.
- **Quorum endorsement.** All $`N`$ keys in a range are created within a few slots of one another. Validators check the signer attestations, then endorse a single Merkle tree over the descriptors of the range. That way a quorum of endorsements is one list that spans all $`N`$ keys. After the committee's epoch is over, forging this list demands a quorum of $`2f + 1`$ old vote keys (fewer if validators are lagging), while forging signer attestations demands $`f + 1`$.
- **A root key.** After its holders have seen a quorum of endorsements, a long-term [root key](../test-skipped/nilas-root.md) signs the root of the tree. At that point a client need not know any committee at all. A root key that keeps the rejection test is expensive per signature. Here, however, one of its signatures covers $`N`$ keys, so its cost is small. The root key can be [packed Moulin](../test-hidden/moulin-packed.md), a kind of majority Moulin in which the test runs as one joint computation under an honest majority. In this role it dispenses with its sealed layer against repeated and copied state, and at 4 validators it runs unpacked.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-signer-slots-dark.svg">
  <img src="../../figures/side-signer-slots.svg" width="640" alt="Four validators each coordinate their own slots, under a short-lived key that a partner shares, and both holders of a key sign. The root key signs a tree of all keys once, covers a new set of keys after a handover, and then moves to the new committee.">
</picture>

**Figure 1.** The keys are interleaved by slot, and the root key certifies all of them with one signature. A handover, the change of committee, ends all the keys, and the handover block itself is covered by the first signature of the new epoch.

The figure has four validators, giving $`f = 1`$, and each key is shared by two holders: the coordinator and one partner.

## Moving the root key

Shares of the root key must leave an old committee. Each handover *moves* the root key, dealing its shares afresh to the new committee and sending them under ML-KEM encapsulation keys generated solely for that move. Every party, old or new, derives the new committee and its threshold from its local chain. It approves a move only if each encapsulation key verifies as belonging to the corresponding member. Otherwise a corrupt coordinator could name holders or keys under its control, and the old holders would deal it enough shares to reconstruct the root key. After the shares are dealt, the new holders sign the public record of this sharing with the very key that is being shared. This takes a single standard signature, and a record from a peer counts only with it. For the old holders, the signed record signals that they may erase their shares, and that they may leave when enough members hold it. For later newcomers, it identifies who holds the key. An honest party does not approve the record until every new holder has declared that its share is on disk. Provided that at most $`f`$ of the new holders are faulty or exposed, this prevents the record from stranding the key.

## Limitations

**Root key compromise.** Exposure of more than $`f`$ holders of the same sharing breaks the root key for good. An exposure of a holder counts if it falls between key generation, or the start of a move (failed moves included), and the moment the holders have the signed record of the next sharing. Any number of epochs may pass in that interval. Exposure of a root key holder can stretch over several epochs instead of staying inside one. Theft of vote keys counts in the same way. With stolen vote keys an attacker can take part in a move as a new holder, and a quorum of old vote keys can draw lagging holders into a false handover. Key generation happens before launch, and each initial holder accepts the keys of the other holders because the operators vouch for them.

The same number of vote keys makes lists of votes fail. A handover on a quorum of attestations, on the other hand, becomes safe for good as soon as $`f + 1`$ unexposed vote keys from its epoch are erased while at most $`f`$ members are faulty. For a key passed on over slow links, [it is hard to do better](../walls/handover.md).

**Lagging validators.** Each epoch, validators make fresh vote keys and erase the previous ones. Until the validators have erased them, $`f + 1`$ old vote keys can present a false final block to a validator still unaware of the handover. A validator in that position that still holds a share of a signing key signs the false block with $`f`$ cheaters. Accordingly, a share expires after an hour on the validator's local clock, which closes the gap for keys certified before the handover. For keys with more than $`2f`$ signers, the gap closes once $`f + 1`$ honest validators have erased their old vote keys. Signer attestations stay forgeable for longer, until $`2f + 1`$ unexposed old vote keys are erased and $`f`$ are left.

**Stalled moves of a Moulin root key.** Packed Moulin reuses the resharing of majority Moulin, and that resharing cannot identify a cheater. The consequence is that one corrupt member of the new committee can make every attempt fail, one corrupt old holder can do the same to each attempt it is drawn for, and a member that is down stalls the move as well. An attempt that draws an old holder that is down, or that has stopped before its release, fails in the same way. Meanwhile the old holders stay in place, continuing to sign and remaining exposed.

**Other limitations.** Seeds have to be secret, and the state of the generator that produces them must not reproduce earlier output. When a validator restarts, the keys it belongs to come to an end. The signature does not name any signer, and it gives the chain [no random seed](group-key-on-a-chain.md#differences-from-a-bls-key). Following a handover, clients of the root key wait for the first certificate from the root key. The coordinator of the root key's sessions changes every 300 heights, so $`f`$ cheating coordinators in a row can stretch that wait to $`f + 1`$ such windows, and cheaters can [stretch it further](../../specs/side-signer.md#7-what-it-gives). For windows shorter than about 50 s, one cheater in the root key's signing sets that responds at the last moment before each deadline brings the root key to a standstill, since it stretches a signature to [26 waits of 2 s](../../commonware/attacks/tests/side_root.rs). The bounds for lists of votes, Nilas and the root key are separate, and no theorem combines them into one game.

## Signing one message delay after finality

Signers could open their nonces as soon as a block is proposed, and hold their responses back until the block is final. That would bring the signature to one delay after finality, down from three. Moving a signer's decision from the opening to the response leaves Nilas's bound intact, at [a loss of about 12 bits](../../proofs/short-keys-steps.md#1-nilas-counted-by-responses)<sup>[Lean](../../lean/Nilas/Main.lean#L61 "Nilas.Sent.bound")</sup>. For any group of up to 67 signers, that loss is confined to SelfTargetMSIS<sup>[proof](../../proofs/short-keys-steps.md#1-nilas-counted-by-responses)</sup>. Whether this form composes soundly with the chain's finality is not known. A proposal that never becomes final has had its nonces opened all the same, which is why Nilas counts it against the key's short lifetime. With 9 or fewer signers the budget is [227,400](../../code/calc/short-keys/rows.py) and a dropped proposal [is charged 49<sup>2</sup>](../test-skipped/short-lived-keys.md#metering-the-leak-with-a-ledger), so 95 of them use up a key.

## Related designs

Lists of votes involve no shared secret, but the client reads the list from end to end. A client of [range keys](range-keys.md) also ends up with two signatures, one on the key and one on the header. Each validator, however, holds every key for a range of heights, so any quorum can sign. Such keys can be generated beside $`f`$ cheaters, given an honest coordinator, authentic links to it and timely replies ([Theorem P](../../proofs/range-keys.md#2-theorems)). A long-term root key that itself [signs recent final blocks](moulin-majority-ahead.md) has no use for short-lived keys, and a list takes care of the newest block. An [aggregate](../aggregate/aggregate.md) of the votes dispenses with a shared secret, reaching the level of AES-128 against classical attackers under assumptions up to rung 4b of [the ranking of assumptions](../ground/assumptions.md), by its form.

## Credits

Nilas is paired here with Simplex consensus as Commonware implements it, and the committee handover is the one from [the page on committees](committees-and-clients.md).

[Specification](../../specs/side-signer.md) · [the chain's theorem](../../proofs/simplex-lists.md) · [code](../../commonware/side)
