# Two halves with corruption of both the outsider and a holder

Below are four extensions of [two halves](two-halves.md), each tolerating corruption of both the outsider and a holder under a single long-term key. Every one of them continues to output a single standard ML-DSA-65 signature, accepted by the unmodified FIPS 204 verifier.

## Setting

Under [two halves](two-halves.md), the key is divided into two short halves. One half is held by an outside server, called the *outsider*; the other is known to every member of the signing group of $`N`$ *holders*. Each holder answers only once, which keeps signing cheap.

That premise is a strong one. Together, the outsider and any single holder have the key, even when the attacker corrupts the two years apart. We say a party *is corrupted* once the attacker has read its disk and memory. From that point on, the attacker controls the party.

Each extension relaxes this premise differently:

1. **Two gated servers.** The halves sit with two servers, and the holders' role is limited to approving sessions.
2. **An outsider beside committees.** Dividing the holders' half into pieces leaves a small coalition of corrupt holders without one of them.
3. **Fresh halves.** At every *epoch*, a fixed span of time, the halves are renewed, so corruptions that fall in different epochs cannot be combined. This variant is inexpensive, yet its tolerance for a corrupted outsider extends to only a few epochs.
4. **Compiled holders.** The holders jointly act as one party of a two-party signer, for instance Graupel. The limit disappears, though the cost is much higher.

The end of the page covers what the epoch-based forms require and the limits that all four share.

## Two gated servers

Here each half goes to one of two servers, and the pair run [Rime](rime.md) as a two-party signer. All remaining parties are *approvers*. An approver approves a session by sending each server a *tag*, a 32-byte MAC on the message, the session name and the server. Neither server signs until $`T`$ distinct approvers have tagged the message and the session name that the server forms itself; servers that behave this way are *gated by approvals*.

As a result, a single server colluding with $`T - 1`$ approvers does not obtain the key. The argument uses the two-party signer as a black box, and [Lean proves it](../../lean/WiderHalves/Gate/Main.lean) for tags from a pseudorandom function under keys from a dealer, and classical random oracles. It takes a signer whose game shows the message and the session name at the step of approval and lets its caller refuse, and Rime is not put in for this signer. It also needs exactly one approval check per key, with no other path to approval.

Approving is the least expensive role in any of the four forms. An approver sends one tag to each server, and new tags for a new session if a session fails.

The form has three limits:

- No key material travels with the approvals. An attacker who corrupts both servers has the key and can disregard the approvers.
- Between messages the servers hold nonces in memory, which means a cloned server can leak its share.
- That state is avoided by [four servers that wait for approvals](../test-opened/stateless-helpers.md#servers-behind-an-approval-check), which require two extra servers.

## An outsider beside committees

Here the outsider stays, and it may collude with as many as $`f'`$ holders. The holders' half is divided into pieces, each derived from the seed of a [committee](committee-signers.md), meaning a set of holders who share a seed and jointly act as one party. Committees are picked such that every set of $`f'`$ holders is missing at least one piece, while every set of $`T`$ holders contains $`f' + 1`$ members of every committee.

The smallest instance has one corrupt holder at 17 of 25. Two committees with 12 and 13 holders are enough. The corrupt holder sits in one committee and so lacks the other's piece, and every group of 17 holders contains at least four members of both committees. Counting the outsider's half, there are three pieces in total.

### Two rounds

The outsider, which coordinates signing, may now collude with a holder. Working with a corrupt signer, a coordinator can run a birthday search for a challenge of its choosing. By [the lower bound on rounds](../walls/rounds.md), a single round would be safe only if the space of that search were 155 bits wider. Signing instead proceeds in two rounds:

1. The outsider draws fresh nonces, commits to them and names a set of $`T`$ distinct holders. A committee's nonces come from its seed and a hash of the rule, the message and this commitment. Each committee answers in slices, sending the *rounded images* of its nonces, and each holder tags the images of its committees. The outsider tests the tags of all $`T`$ holders. It adds all the images together into one *sum*, which fixes the challenge, and runs its own rejection test first.
2. The outsider asks only for the attempts that it accepted. (One nonce used with one challenge makes up an *attempt*.)

A holder answers either round only for a message that it approves, and the outsider takes each step of a session once.

### The keeper

Security comes down to one rule: no committee may ever answer on a false sum, one that is not the true total of the images. The first request fixes a committee's nonce. A committee that answered on two sums would use one nonce with two challenges and leak its piece.

No party can confirm that a sum is true unless it holds, from every other signer, a tag on the images that the signer's committees sent in the first round. Those tags are not sent to every member. Instead, the request names one signer in each committee to check them, its *keeper*.

- The remaining members compute their answer on any sum they are shown, encrypt it under a key derived from the committee's seed, the request with its signers and keepers, that sum and the answer itself, and send it in slices. They never send this key.
- The keeper checks both the tags and the opening of the outsider's commitment, then adds up the rounded images itself.
- The keeper's message is just the key, with no slice, and that key decrypts no answer except the one computed on the true sum.

One variant has the keepers [send accept bits first](rime-shorter.md#accept-bits-before-responses), reporting which attempts pass before the other members are asked. This saves bytes and costs about one more round.

### Costs and limits

Even with an outsider that may collude with a holder, signing stays at two rounds. The expense lies in the tests. Every piece gets a test of its own, just as each signer in [Rime](rime.md) tests its own piece, and all these tests must pass on one and the same attempt. Each piece multiplies the number of attempts, and there are more pieces the larger $`f'`$ is. At 17 of 25 there are three pieces for one corrupt holder and six for two.

Five more limits apply to this form:

- Between them, the outsider and $`f' + 1`$ holders have the key.
- A single fault suffices to expose a piece. A keeper that miscomputes its sum once, or a member that makes one error while encrypting, surrenders its piece to a corrupt outsider, so both compute these steps twice. If a member's accept bit leaks through timing or power, the outsider can test that member's piece as often as it likes. An encrypted answer on a false sum would reveal the same bit through its length or slice count. For that reason every member pads its answer to one fixed length and slice count, whether it accepts or refuses. The faults of two halves also hold in this setting.
- One cheater is enough to stop a session that two halves would finish.
- The outsider holds its nonces in memory, and this lets a cloned outsider give a share away.
- Its security notion is weaker than that of two halves. Any attempt that an honest side has announced as accepted excuses a signature on it, answered or not.

Two more variants become possible with committees, and both are sketches. *Leaders in turn* has one party from each of two committees run Rime at 3 of 3 with the outsider, gated by approvals, with the role rotating. *Flooding* drops the tests of all pieces, as [Whiteout's flooding](../test-skipped/flooding.md) does, on a capped key. Each further piece then adds no attempts but shortens the lifetime of the key.

## Fresh halves

In this setting, $`2T \gt N`$ and the holders keep Shamir shares of the key. Each epoch has a set-up of two steps, run while the epoch before it is still open:

1. From a new seed, the holders derive a new *fresh half*; all of them know it.
2. Using their shares, $`T`$ holders open to this epoch's outsider the remainder of the key, which is the key minus the fresh half. This remainder is the outsider's half. The opening is that of [the flooding form](../test-skipped/two-halves-flood.md#the-halves-for-one-epoch), with its rules on masks, lists, tags and faults: each holder subtracts from its share a point of a polynomial of degree $`T - 1`$ through the fresh half, and the outsider keeps the remainder only if it and its second part are short. At a lower degree, the points and $`T - 1`$ shares read in another epoch give the key.

Both sides then sign as in two halves, the outsider under a nonce key that it draws for this epoch, and all under a rule's hash that names the epoch's set-up.

The set-up reveals nothing about the key to fewer than $`T`$ holders, because the fresh half comes from a new seed, their Shamir shares are uniform, and the remainder is sent only to the outsider, over private links. The outsider's view is the key minus a short half unknown to it, which is to say the key under the noise of one half. Such a view is a *look* at the key, in the same sense as for the [warded signer](warded-signer.md).

Any two sets of $`T`$ holders intersect, and an honest holder helps open only one half in each epoch. In an epoch where no holder is corrupted, the attacker is thereby held to at most one look.

The key is drawn from a distribution wide enough to withstand $`m`$ looks. With such a key, the outsider may be corrupted in up to $`m`$ epochs and holders in the rest, under two conditions:

- the outsider and a holder are never both corrupted in one epoch;
- summed over all epochs, at most $`T - 1`$ holders are corrupted.

The argument is a sketch and treats the epochs in which the outsider is corrupted as fixed in advance. For an attacker that picks them adaptively, the reduction has to guess them, and guessing up to two epochs among 120 loses 12.8 bits.

A party read while it holds the state of two epochs counts as corrupted in both. Nobody counts the looks: an unseen read of the outsider spends one in each epoch until a list names a new key, and enough of them give the key. Tolerating more looks calls for wider halves, and the wider a half, the less often it passes its tests. The bound $`m`$ is unavoidable: [short shares cannot be refreshed indefinitely](../../proofs/refresh-short-shares.md). [Flooding for two halves](../test-skipped/two-halves-flood.md) lifts the bound by skipping the test, and puts a cap on the number of signatures in its place.

### The key check

Apart from the rejection test, Rime runs a secret *key check* on each share. This check bounds how long $`c\mathbf{s}`$ can be, where $`c\mathbf{s}`$ is the shift that a share $`\mathbf{s}`$ adds to a response under the challenge $`c`$. A direct check on the outsider's half is forbidden. The holders know the fresh half, and the key is the sum of the two halves, so each verdict would reveal a bit of the key. The key and the fresh half are instead checked once each. With both bounded, so is their difference, which is the outsider's half.

What the looks leave hidden is an MLWE secret, at distributions that differ from the standard's.

## Compiled holders

It is short shares that impose the bound $`m`$ on looks. [Graupel](../test-hidden/graupel.md) and [unaided Moulin](../test-hidden/moulin-unaided.md) hold uniform shares instead, and their proofs cover $`2^{22}`$ *moves*. A move reshares the key to a new committee. In each committee the corrupted members are fewer than the threshold and are fixed at the outset. Compiled holders get around the bound by means of those moves.

The construction with two halves has a general form. The holders can act together as one party of a two-party signer if the other party, here the outsider, speaks first and the signer withstands the corruption of either party. Such holders are said to be *compiled*. Running their party from a common seed, they all compute the same messages. Each holder sends one $`T`$-th of the messages, and $`T`$ tags bind them all to the protocol.

Other conditions on the two-party signer include these:

- between sessions the party holds no state besides its key;
- its replies do not betray a refusal through their length or timing.

Each signer in this note would need modifying to meet these conditions.

A multi-round session is stateful. Its coins come from the seed and a name that hashes a set of $`T`$ holders with a fresh value from each of them and from the outsider. A holder takes a name only if its own unused value stands at its place, and spends the value in that act. Otherwise a corrupt outsider could run the same coins twice, after a restart or on another set. Under a *label* that chains the steps so far, a holder takes each step once at most, and takes no step after the session has ended. If the labels did not form this chain, a corrupt outsider could fork the session and have one nonce used with two challenges.

A move opens each epoch. It transfers the key to a new outsider, and to the holders under a fresh seed and fresh link keys. If the two sides are corrupted in different epochs, each epoch's committee of two includes an honest party. Fewer of its members than the threshold are then corrupted, which is the condition those proofs place on each committee. Hence we expect a long-term key to remain secret. No small bound is placed on the number of epochs. This requires the old outsider to take part in every move or to have a backup.

This step is open. Graupel and unaided Moulin both stop when a refusal occurs, so neither fits it as specified. The argument for compiled holders reaches their signing and not their moves, which erase keys and keep records between sessions. For signing considered on its own, Graupel can be used as it is if [one holder works for each batch](../test-hidden/outside-evaluator.md#cost-and-comparison-with-approval-checks), gated by approvals.

The form comes with four limits:

- The form is expensive, since each holder does all the work of the party that it plays.
- If one honest holder approves a move to a false outsider, an attacker that has corrupted $`T - 1`$ holders learns the key.
- A session can be stopped by one cheater.
- Sessions are kept in the holders' memory, and a cloned holder can therefore give a share away.

## Requirements of the epoch-based forms

The forms that renew halves or shares in epochs are subject to more requirements and limits:

- **Keys renewed by epoch.** New identity keys come from a trusted list, and each epoch has new keys for tags and a new key for the outsider's nonces. If one honest holder works from a false list, $`T - 1`$ shares suffice to compromise the key.
- **One process per holder.** Fresh halves need each holder to run one process on a disk, with memory that is never cloned or reset. A cloned or reset holder can open a second half in one epoch.
- **Reliable erasure and clocks.** The network must have no say over the clocks. A party with a lagging clock is stuck in an old epoch, and no renewal happens there.
- **Restarts.** With fresh halves, a restart of the outsider, or of more than $`N - T`$ holders, stops signing until the next epoch.
- **Unidentified cheaters.** One cheater can spoil the set-up of an epoch and stay unidentified.
- **Stalled moves.** If only two shares hold the key, a move that stalls loses the key or else the renewal. Shares erased on a fixed date can be lost during a stall, while shares erased upon completion of the move linger for the length of the stall. [No rule achieves both properties](../../proofs/adaptive-mobile.md#7-what-an-outage-costs).

## Limits common to all four

- A corrupt outsider ends up with several signatures on an approved message.
- The keys for committees and fresh halves, and the tag keys of the gate, come from a dealer. As in [two halves](two-halves.md#limitations), a machine takes a store only from the dealer named for the group and keeps one store for each identifier.
- Apart from the gate, the forms are sketches, for classical queries and a hash that the reduction programs. For committees and fresh halves they run to $`2^{64}`$ requests, and no count of these is kept.

## Related work

The credits given in [two halves](two-halves.md#related-work) also apply here.

- [Lindell](../../references.md#lindell19) considers approvers that have no key material and concludes that they are too weak. The gated servers suffer from the same weakness.
- [Gerhart et al., 2026](../../references.md#gkpf26) place a group on replicated seeds beside the outer signers of *MuSig2* and give one piece to each set of $`f'`$ parties. Our committees work in much the same way.
- [The committee signer's page](committee-signers.md#related-designs-and-prior-work) gives credit for committees that play one party and for the coverings that choose them. Our keeper is a variant of the [sealed release](committee-signers.md#limits) of that signer.
- In [Friedman et al., 2024](https://eprint.iacr.org/2024/253), a network under threshold encryption plays the second party of two-party ECDSA. Their scheme stays secure if the first party is corrupted together with fewer than a threshold of the network.

Fresh halves continue a long line of work on share refreshing.

- [Nicolosi et al.](../../references.md#two-schnorr) refresh two Schnorr shares with one side corrupted at a time. [Intrusion-resilient signatures](../../references.md#ir02) follow suit, against [a mobile adversary](../../references.md#oy91) and with [new keys after a break-in](../../references.md#chh98).
- [*Hermine*](../../references.md#hermine) refreshes short lattice shares, but only a bounded number of times.
- In the sense of [Kim et al.](../../references.md#klss23), a look is a hint. [*Mithril*](../../references.md#mithril) analyses a split key along the same lines (section 3.3 of the ePrint version).
- [A renewal of Glaze](../test-hidden/glaze-renewal.md) runs down a budget of looks, one look to a committee, with no outsider present.

For MPC, the step behind compiled holders is known. [Lu, Zhang and Ren, 2023](https://www.computer.org/csdl/journal/tq/5555/01/10273598/1R6t6uWsYRW) convert any passive two-party protocol into one for $`N`$ parties on a common seed and a passive server. Their starting point is the emulated parties of [Damgård, Orlandi and Simkin](https://eprint.iacr.org/2017/908): there a group plays one party jointly. To this, our construction adds a threshold, an active outsider and the chain of labels. [Seeded Graupel](../test-hidden/graupel-seeded.md) also runs its preprocessing among holders on common seeds.
