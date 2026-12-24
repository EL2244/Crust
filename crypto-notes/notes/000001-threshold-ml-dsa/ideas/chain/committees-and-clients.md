# Light clients for committees without a group key

This page explains how a light client follows a chain whose committee certifies blocks with [lists of ML-DSA votes](vote-lists.md), how leaked keys of past validators can be used against such a client, and how lists can regain the forward security that threshold BLS obtains from resharing. The construction gives every committee term a fresh vote key and adds, at every change of committee, a second signature that is made only after finality. For background, see [what a chain takes from BLS](commonware.md).

## Background

A *light client* confirms that a block is final without running the chain itself. With threshold BLS the task is simple. Since the validators each hold a share of one group key, a single public key verifies the certificates of every epoch, and the client never learns who the validators are. At a change of committee the validators *reshare*, handing the incoming committee fresh shares of the same key. Old shares cannot be combined with new ones, and honest validators are expected to erase them. Provided they do, a machine that is sold later holds nothing capable of signing. This property is the forward security of BLS, and it depends as much on erasure as on resharing.

Vote lists lack a group key. A list consists of $`T`$ separate ML-DSA signatures, each from a different voter. Hence the client must know the committee's membership, and that membership changes. The standard answer has every committee sign for its successor. The client checks the resulting sequence of signatures committee by committee, starting at one it trusts and ending at the newest. Whether this suffices turns on the number of steps and on what follows when a past committee's keys leak.

## Setting

As with [lists of votes](vote-lists.md), we take $`N = 3f + 1`$ validators, at most $`f`$ of which are faulty. We refer to this as the *fault assumption*. A quorum has $`T = N - f = 2f + 1`$ members; with $`f = 8`$ that is 17 of 25.

Progress happens in *views*, and every view has a single leader. Within a view, validators begin by voting to *notarize* the leader's block. Each then casts a second vote, either to *finalize* the block or, once a timeout expires, to *nullify* the view, but never both. With a list of $`T`$ finalize votes the block becomes final, whereas $`T`$ nullify votes skip the view. Consequently a validator casts its finalize vote without yet knowing whether the block will become final, and a view that was skipped may nonetheless contain a few finalize votes.

Every block extends an earlier one, called its *parent*. The only part a client reads is the block's *header*, [a short record](../../commonware/core/src/header.rs) containing the height and four digests, including those of the parent and the body. Heights fall into fixed-length *epochs*, and changes of committee are allowed only at epoch boundaries.

## Verifying across committee changes

Most epochs leave the committee as it is. We introduce the following terms:

- a *term* is a consecutive stretch of epochs with the same committee;
- a *handover* (a *turn* in the specification and the proofs) is the block that closes a term and passes office from one committee to the next.

A handover's header has an extra field holding the digest of the next committee, meaning the digest of its $`N`$ identities and vote keys.

Every vote signs its term's *domain*, namely the digest of the handover that opened the term. Honest validators sign under a domain only for as long as that term lasts. It follows that, when the fault assumption holds for the term, a single valid list proves the block final and also proves that this committee was still in office at the time of voting.

The client works like this.

1. It begins at a trusted handover, genesis for example, and uses the digest in that header to fetch the committee.
2. Any later header in the same term needs only one list of votes from that committee; the intervening headers are never read.
3. On reaching the next handover, it verifies $`T`$ signatures from the outgoing committee, uses the digest in the handover's header to fetch the incoming committee, and goes back to step 2.

The number of steps equals the number of committee changes, regardless of how many epochs elapse (Figure 1). Servers are not trusted, and all they can do is delay or withhold.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-walk-dark.svg">
  <img src="../../figures/chain-walk.svg" width="640" alt="Epochs are grouped by term. The client steps from genesis to each handover, skips the epochs inside a term, and ends at the newest header.">
</picture>

**Figure 1.** The client verifies one handover per committee change, independent of how many epochs there are.

A read amounts to a few signatures and committee entries. For a later header in the same term, the client needs one list of $`T`$ ML-DSA signatures. A handover, like the first read, requires one list together with $`N`$ new committee entries. By comparison, a BLS client reads a single short signature alongside each header.

## Long-range attacks

Validators leave, sell off their hardware and forget about their backups. Imagine that some party later collects $`T`$ vote keys belonging to a past committee. Signatures made with those keys continue to pass verification. With them the holder can sign a false handover naming a committee of its choosing, which steers every client that starts below that point onto a false chain. This attack is known as the long-range attack by posterior corruption [[Daian, Pass and Shi, 2019](https://eprint.iacr.org/2016/919)]. If keys are long-term, the fault assumption has to hold for every past committee indefinitely.

Nothing about the attack is particular to lists. Consider a verifier whose only inputs are a fixed anchor and a certificate. Assume a quorum, acting alone, can hand the chain to any new successor using inputs that any party can produce. Then a party holding that quorum's old state, together with the messages sent up to that point, can carry out the same steps offline toward a successor it picks. Daian, Pass and Shi proved a bound along these lines, and they have newly joining parties begin at a recent checkpoint. BLS does not escape this either. As [Commonware's documentation](https://docs.rs/commonware-glue/2026.10.0/commonware_glue/dkg/probe/index.html#trust-model) puts it, "a threshold of shares from an earlier epoch can sign for any round".

Because a key that continues to verify cannot be revoked, the harm must be [confined in time](../across/patterns.md). There are three ways to do so:

1. deleting the old secrets;
2. having the client begin at a more recent block that it trusts, called a *checkpoint*;
3. using a clock to limit how long old keys remain valid.

What follows develops the first option. Checkpoints come up in the section on limits, and clocks in the one on alternatives.

## Fresh vote keys for each term

A validator has a long-term *identity key*, used to authenticate its network links, and a *vote key*, used to sign its votes. Erasure requires that a vote key be used for a single term. In BLS, erasure happens by resharing the group key. A list has no group key and so nothing to reshare, and fresh keys are all it needs.

In the course of a term, every validator generates a new vote key and *posts* it. That is, it places the public key in a block, signed with its current vote key under the current term's domain. The handover lists the posted keys of continuing members along with the keys of new members. After it, the old vote keys are erased. No private data is transmitted and there is no dealing that could fail. A handover does, however, stall as long as more than $`f`$ continuing members lack a posted key.

A post carries a signature under the vote key rather than the identity key. Were it signed with the identity key, a single stolen copy of that key would be enough to occupy a member's seat at every later handover, without approval.

The fault assumption is now stated per member, over a window that closes once that member's key for the term is erased. A thief who reads the key in use can post under it a key it controls. The window therefore begins when the member generated the most recent key that genesis or a membership change seated for it. Assume that in each committee no more than $`f`$ members are corrupt or suffer a break-in within their windows, until $`f + 1`$ other members have erased. Under [premises on the engine, the stores and the operators](../../proofs/simplex-terms.md#1-the-model), every term then has no more than $`f`$ faulty members up to that point ([Theorem 5 on terms](../../proofs/simplex-terms.md#4-from-one-term-to-the-next)). A read-only break-in is not counted at a handover that lists, for the victim, a key that it generated after the read from fresh bytes unknown to the thief. Keeping windows short means handing over often, even with unchanged membership, and every handover adds a step that the client has to take.

### Erasure alone is not enough

It would be good if one member's failure to erase did no harm once the others had erased. A short run shows otherwise. Four validators make $`f = 1`$ and $`T = 3`$, and the fourth of them is corrupt.

1. In view 1 a block $`Z'`$ is notarized, and the first validator casts a finalize vote on it.
2. The second, third and fourth validators time out and nullify view 1. Three votes form a quorum, so the view is skipped.
3. In view 2 a competing block $`Z`$ on the same parent is finalized. Every validator has followed the protocol, and the finalize vote on $`Z'`$, the only one cast, is public.
4. The term ends. Validators one and two erase their keys, but the third crashes before erasing. Long after that someone reads its disk, which also holds its key in later terms unless a change has removed it.

The first validator's old vote and the keys of the third and fourth validators now furnish three finalize votes on the skipped block $`Z'`$.

Generally, a skipped view has $`T`$ nullify votes, at least $`f + 1`$ of them honest, which leaves room for up to $`f`$ honest validators to have voted to finalize. The list can then be finished at any time with $`T - f = f + 1`$ keys, the $`f`$ corrupt ones and one other. If $`Z'`$ is a handover, the client follows a false committee onto a block that was never final.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-late-key-dark.svg">
  <img src="../../figures/chain-late-key.svg" width="640" alt="Four validators. One old finalize vote, one corrupt key and one key read late complete a list on a skipped block. A statement signed only after finality has no stray signatures to complete.">
</picture>

**Figure 2.** Finalize votes go out before finality is known, so some are for blocks that never became final. The right column shows the next section's statement, which is signed after finality and leaves no stray signatures behind.

## Attestations after finality

A second kind of statement closes the gap. An *attestation* reads "this header is final", and a validator signs one, under the term's domain, only after it has seen the finalization. Both words mean something else in Commonware, where "attestation" is the signature of a vote and "term" a leader's run of views.

Under the fault assumption no honest validator attests a false header, so one honest attestation is proof enough, and every set of $`f + 1`$ attestations contains an honest one. At 25 validators a client is therefore convinced about a recent header by 9 attestations. A list needs 17 votes. These attestations form the weak certificate of [distributed quorum signatures](https://arxiv.org/abs/2607.17700), handed to an outsider. Each validator signs once more, off the latency path.

Handovers get a stricter rule. Clients trust one for years, and in that span $`f + 1`$ keys may leak. A handover is accordingly accepted only with the full quorum of $`T`$ attestations (Figure 3).

1. On seeing the handover final, a member signs an attestation for it with its old key and broadcasts that attestation.
2. Once a member has $`T`$ attestations, it erases its old key and enters the new term, both in one write to disk.
3. There is no other way into the new term. Existing members who stay, newcomers and clients cross a handover only on $`T`$ attestations.

Over timely links, the third rule lengthens each handover by one message delay, if the nodes run level and attest handovers alone. Corruption or crashes of up to $`f`$ members cannot stall it, since the other $`T`$ all attest.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-handover-dark.svg">
  <img src="../../figures/chain-handover.svg" width="640" alt="A handover in time: a fresh key is posted, the handover is finalized, the member attests it, and on N minus f attestations it erases the old key and enters the new term.">
</picture>

**Figure 3.** The keys of one validator across a handover. A key is exposed from generation to erasure, and one break-in can thus count in two terms.

### Security of handovers after erasure

A key is *unexposed* if no attacker has read it before its erasure.

**Claim.** Fix a term that began at a true handover, in which at most $`f`$ members are faulty until $`f + 1`$ of its members have erased unexposed keys. Then any header that names the term's domain and at some point gathers $`T`$ attestations is on the one true chain, no matter what is read later.

After those erasures an attacker can steal at most $`N - (f + 1) = T - 1`$ keys, one short of $`T`$. Any $`T`$ signers must therefore include a member that erased an unexposed key. That member made its attestation before erasing, when the term had at most $`f`$ faulty members and only one final chain, and the header is accordingly final. In the run above with four validators, $`f + 1 = 2`$. Once validators 1 and 2 have erased, keys 3 and 4 can make two of the three attestations needed, which is not enough. An [induction over handovers](../../proofs/simplex-lists.md#4-the-proof) shows that a client that obeys the third rule reaches true terms only ([Corollary 3 on lists](../../proofs/simplex-lists.md#3-the-theorem)). As for [finality](vote-lists.md), the bound is the number of honest keys multiplied by the advantage against ML-DSA, plus a collision term.

Erasure is a premise of the claim. The claim says nothing about whether a key has truly vanished from memory and disk, or about progress. A [pen-and-paper argument](../../proofs/simplex-progress.md#5-items-and-turns) shows that, under explicitly stated timing rules, all honest members that are running pass a final handover and $`N - 2f`$ of them erase their keys within bounded time. A due handover is proved to occur for epochs longer than a certain bound.

The $`f + 1`$ erasures are at risk in one case. When the handover arrives, a slow or censored member may lack a key posted in the chain. Denying such a member a key would let a mere delay silence honest members. Once $`f + 1`$ members are silent, the voters number only $`T - 1`$, and no later block could undo that. This is avoided by having such a member *carry* its old vote key into the next term, and a handover is valid only if at most $`f`$ keys are carried. If $`f`$ members are corrupt and $`f`$ keys are carried, $`N - 2f = f + 1`$ honest members have a key to erase. That is the required number, with none to spare.

During a term, $`f + 1`$ keys are enough to break it. They can vote on both sides of a split network and finalize two valid rivals. The table below is about the period after the term ends, when honest members have stopped signing. For each object it gives the number of the term's keys that an attacker needs to forge it, before and after the erasure of $`f + 1`$ unexposed keys. The *skipped blocks* in the table are blocks like the earlier $`Z'`$, which collected some honest finalize votes in a view that was later nullified.

| Object | Keys needed | After the erasures | Why |
|-|-|-|-|
| finalization list on any header | $`T`$ | impossible | only $`T - 1`$ keys remain |
| finalization list on a skipped block | $`f + 1`$ | still $`f + 1`$ | $`f`$ old honest votes stand there |
| $`f + 1`$ attestations on any header | $`f + 1`$ | still $`f + 1`$ | $`T - 1 = 2f`$ keys remain, which is enough |
| $`T`$ attestations on any header | $`T`$ | impossible | only $`T - 1`$ keys remain |

In short, a finalization list or $`f + 1`$ attestations suffice for a recent header while the term's keys are still guarded, and a handover calls for $`T`$ attestations. An old header below an attested handover is taken by its digest, and never on a finalization list or on $`f + 1`$ attestations, which $`f + 1`$ of the term's keys can still complete (the two middle rows). The handover's header contains its parent's digest, the parent contains the digest of the header before it, and so on back to the old header. Alternatively, a handover could commit to a Merkle root over all earlier headers, and a client would then fetch a header with a Merkle path.

## Limits

Key refresh weighs on clients. A key that has been erased vouches for nothing afterwards, so the client must follow every handover as a separate step, reading a list and $`N`$ new entries. Weekly handovers amount to 52 steps per year, whereas BLS refreshes every epoch without any effort from clients. The number of keys in the security bound also grows. With 25 validators and a handover every three hours, $`25 \times 8 \times 365 = 73{,}000`$ keys enter it each year, and the reduction, which must guess the forged key, [loses](../across/margins.md) roughly 16 bits, the logarithm of that count.

Recovery from a break-in is not automatic. Reading a disk gives a thief the current vote key, plus the following one if the victim has drawn it already. Because the chain recognises just the first post by a member in each term, the thief can post a key that it controls ahead of the victim, in every term. An adversary able to censor blocks need not post at all. It drops the victim's post, and the stolen key is carried forward. Once $`f + 1`$ keys are carried, $`f`$ of which may be the cheaters' own, no handover is valid, and the term continues under the keys that were read.

There is one way back for the victim, the way a newcomer comes in, with a key drawn after the break-in. Under our specification, a new list of members and keys takes effect as a change that $`T`$ current keys approve. Of these, at least $`f + 1`$ are honest, and the next committee's soundness equals that of their checks on who holds each key.

There is no way to verify erasure. Backups and stray in-memory copies leave a window open, and validators that have left have no incentive to erase [[Tas et al., 2023](https://arxiv.org/abs/2207.08392)]. Progress is not evidence of erasure. Together, the $`f`$ corrupt members, $`f`$ members with carried keys and one further member form a quorum of $`2f + 1`$. This quorum can run the next term while the remaining $`f`$ lag behind, and at that point just one key has been erased.

Double votes can come from a restored disk. A validator restarting from an older copy of its disk still holds its key but has lost track of its most recent votes, which places it among the $`f`$ faulty. A copy that predates the current key cannot vote in the ongoing term; short terms bring this as a side benefit. Within its own term, however, such a copy can still vote and attest, so its key does not count as erased while such a copy can be read or restored. In the specification, keys and chain state are kept in separate stores, and each store has a counter that is raised at intervals. If only the chain store is lost, or if it is set back by two or more raises, the node, before it signs again, erases a key that may have voted.<sup>[proof](../../proofs/simplex-terms.md#3-restarts)</sup>

In some cases a start requires a checkpoint. When more than $`f`$ members are lost at a handover, $`T`$ attestations may never form, and the chain needs a checkpoint, that is, a recent handover obtained from a trusted source. Checkpoints are the second of the three ways to confine long-range attacks, because a client starting from one relies on no older committee.

Three smaller limits are taken up, together with the rules and their attacks, [in the companion page on clients](../../security/chain-clients.md).

- With $`N`$ members, a committee tolerates $`\lfloor (N-1)/3 \rfloor`$ faults. If one member of 25 leaves, the remaining 24 tolerate 7, and the same 8 cheaters exceed that.
- Until it has caught up, a newcomer is a silent member, which is why a change waits until every newcomer has shown that it follows the chain.
- Under BLS and with lists alike, no certificate shows freshness, so a server can hide newer blocks.

## Alternatives

### Trusting periods

A *trusting period*, which [CometBFT's light client](https://docs.cometbft.com/v0.38/spec/light-client/verification/) uses, is the third method for confining long-range attacks. Each header bears a timestamp. A client rejects any step that falls more than a fixed period after the header it trusts. Keys are long-term and do not have to be erased. A client that stayed away too long must obtain a fresh checkpoint.

Long-term keys make a shortcut possible. The assumption now becomes that no more than $`f`$ keys of the trusted committee are faulty during the period. If $`f + 1`$ of its members have also attested a considerably later header, at least one of them is honest. They can therefore vouch across many handovers in a single step. With erasure the shortcut is unavailable. The same members sign the later header under fresh keys that the client has not yet learned, and the keys it does know have been erased.

### Succinct proofs of the list

Any server can produce a single [aggregate](../aggregate/aggregate.md), which is a succinct proof that the $`T`$ signatures verify. The client then needs only a short identifier derived from the committee's keys, and not the keys themselves. The committee key schemes of [Ciobotaru et al.](https://eprint.iacr.org/2022/1205) for BLS and of [zkBridge](https://arxiv.org/abs/2210.00264) (section 6.1.1) for EdDSA follow the same pattern. Every handover includes the next committee's identifier, which voters [test](../../specs/proved-lists.md). For the genesis committee, the client has to either trust the identifier or derive it from the keys. An identifier expires no more than a list does, so the long-range attacks above, and their remedies, [carry over](../../proofs/aggregate-stores.md#3-groups-and-terms).

The drawback is a dependence on the premises of the proof system, which go beyond the security of ML-DSA itself. The short variant, [two-layer Moraine](../aggregate/moraine-two-layer.md), assumes that a concrete hash evaluated inside another proof retains roughly the bound of an ideal one. That assumption is a heuristic about hashes inside proofs and has no known reduction ([rung 4b](../ground/assumptions.md#the-rungs)). Its security level matches AES-128 against classical attackers. Against quantum attackers that level is [not shown](../../specs/proved-lists.md#6-limits) when the identifier is computed solely from the keys. Because a proof contains no signature, it also cannot count as evidence of double votes.

### Sampling

A server holding $`T`$ attestations can commit to their signatures with a Merkle root and open a random sample [[Micali et al., 2021](https://eprint.iacr.org/2020/1568)]. Since a false claim is backed by only $`f`$ good signatures among the $`T`$, each opening halves the cheater's chance, and many openings are required. Sampling is worthwhile only for large committees, and only when the client itself draws the sample. [Bhatt et al.](https://drops.dagstuhl.de/storage/00lipics/lipics-vol354-aft2025/LIPIcs.AFT.2025.31/LIPIcs.AFT.2025.31.pdf) have the client do the drawing, and [ALBA](https://eprint.iacr.org/2023/1655) reduces how many openings unique signatures require.

A sample proves as much as $`f + 1`$ attestations. That is enough for a recent header but not for a handover, because $`2f`$ stolen keys may be among the $`T`$. Votes do not admit sampling, since every one of the $`T`$ is required.

### Bisection and shared keys

Suppose two servers disagree about the newest committee, and one of them is honest and has the newest handover. In that case each server commits to its chain of handovers in a Merkle tree. The client [bisects](https://eprint.iacr.org/2022/1642) down to the first handover where the two chains differ and verifies only that handover. A [group key beside consensus](group-key-on-a-chain.md), held by a threshold signer that signs final headers, does away with the sequence of handovers but requires a shared secret. [The side signer](side-signer.md) provides a different kind of shared key, namely a short-lived key certified by a long-term root key.

## Related work

[Forward-secure signatures](https://eprint.iacr.org/1999/016) evolve a secret so that stealing it forges nothing from before the theft. [Ouroboros Praos](https://eprint.iacr.org/2017/573) and [Pixel](https://eprint.iacr.org/2019/514) apply them to blockchains. [Algorand's state proofs](https://specs.algorand.co/crypto/crypto-state-proofs) use short-lived Falcon keys to sign a chain of committees, [Proofs of Proof-of-Stake](https://eprint.iacr.org/2022/1642) sign changes of committee under erased keys, and [skipchains](https://bford.info/pub/dec/chainiac.pdf) add links that point forward. [Boneh, Partap and Rotem](https://eprint.iacr.org/2022/1656) refresh keys in a scheme whose signatures name their signers. [Kuznetsov and Tonkikh](https://arxiv.org/abs/2005.13499) update forward-secure keys when the system reconfigures. They install a new configuration only after a quorum of the old one has replied, and an honest member replies only after updating its key (sections 4 and 4.2). The third rule above, under which a handover cannot be passed without $`T`$ attestations, is similar, with the order reversed. Members attest under the old key and erase it afterwards.

A Merkle tree of evolving ML-DSA keys, each drawn from a seed that yields the next seed, is of no use here. A thief who steals one seed can compute all later keys, and each key must be published anyway.

A client can also skip epochs when each vote names its committee with a counter, the way [GRANDPA's set identifier](../../references.md#grandpa-set-id) does. A counter separates a committee that returns from its earlier term. It does not separate two rival handovers that extend the same parent and name the same next committee, and once old keys leak, such handovers are a concern here. Taking the digest of the handover as the domain tells such handovers apart.

## Files

- [The rules, each with the attack behind it, costs and sources](../../security/chain-clients.md)
- [Specification](../../specs/simplex-terms.md), [proof](../../proofs/simplex-lists.md) and the Lean statements on [handovers after erasure](../../lean/Consensus/Statement/Game.lean#L229 "Consensus.StrictSafety, Consensus.strictSafety") and on [a start at a checkpoint](../../lean/Consensus/Statement/Start.lean#L37 "Consensus.StartSafety, Consensus.startSafety")
- [The client](../../commonware/core/src/client.rs) and [the node](../../commonware/epochs)
- [How old shares and keys are retired across the designs](../across/old-shares.md)
