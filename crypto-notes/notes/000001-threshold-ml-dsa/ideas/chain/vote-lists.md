# Lists of votes

This page is about certificates for Simplex consensus that are unaggregated lists of ML-DSA-65 votes, with no group key. It contrasts them with threshold BLS in Commonware's consensus library. [What a chain takes from BLS](commonware.md) explains the setting.

A block on a chain like Commonware's is final once a quorum of validators has voted for it. Threshold BLS folds the votes of that quorum into one certificate of 48 bytes. We know of no practical threshold ML-DSA signer under one long-term key that completes its work within the single message of a vote. Lists have no group key and no joint signature. Each validator votes under its personal key with unmodified FIPS 204, and a certificate is a list of $`T = N - f`$ such votes. Here $`N`$ is the size of the validator set and $`f`$ is how many of its members may be faulty. In the 17 of 25 configuration, $`N = 25`$, $`f = 8`$ and $`T = 17`$.

A list involves no shared secret and adds no round. Finality reduces to two assumptions and nothing further: ML-DSA is unforgeable, and digests do not collide. This is true even under adaptive corruption, in which the adversary decides whom to corrupt while the protocol runs.

Lists lose on size. At 17 of 25 a list weighs 56 kB. A BLS certificate is 48 bytes, growing to 96 when the random seed from which the next leaders are drawn is attached. The other designs take the list as their baseline. For finalizations, [Freshet](freshet.md) does better, with two votes opening one signature.

| | |
|-|-|
| Setting | $`N = 3f + 1`$ validators, up to 1,024; $`T = N - f`$; at most $`f`$ faulty in each committee; adaptive corruption |
| Verifier and key | $`T`$ unmodified ML-DSA-65 signatures under $`T`$ listed keys; no group key |
| Assumptions | the standards themselves: EUF-CMA of ML-DSA-65 in its deterministic mode, and collision resistance; the reduction loses a factor equal to the number of honest vote keys |
| Rounds | none beyond the vote |
| Bytes | vote 3,309 B; list 56 kB at 17 of 25, 222 kB at 67 of 100 <sup>[computed](../../code/calc/chain/sizes.py)</sup> |
| Misbehaviour | an invalid vote is dropped, and two conflicting votes identify their signer to anyone |
| State | the key, and the journal of votes that consensus already keeps |

The [Lean](../../lean/Consensus/Main.lean) development proves finality and the evidence against double voters, on the condition that validators follow the voting rules below. There is [a specification](../../specs/simplex-lists.md) of the design, and [an adapter](../../commonware/scheme), a module that hooks lists into Commonware's published consensus crates. Its costs come from runs on simulated links.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-list-scale-dark.svg">
  <img src="../../figures/chain-list-scale.svg" width="640" alt="One BLS certificate of 48 bytes beside a list of 17 ML-DSA signatures, drawn to scale.">
</picture>

**Figure 1.** Certificate sizes at 17 of 25, the areas drawn to scale.

## Adapting votes to serve as certificates

A leader proposes a block in each Simplex *view*, and the $`N = 3f + 1`$ validators exchange *notarize* votes on that block, followed by *finalize* votes. On a timeout the validators send *nullify* votes instead, so that the chain can leave the view behind. Any $`T = N - f`$ equal votes constitute a certificate. For the certificate to be a list of votes, each vote is signed deterministically, bound to its committee and verified individually.

### Deterministic signing

In Commonware, a validator that waits in a failed view sends its nullify vote over and over, signing each copy afresh. Peers match each signature against the one on the first copy and regard any difference as misbehaviour. The check blocks a hedged signer after a restart in a stalled view, or at its first retry if it keeps no copy of its signatures.<sup>[measured](../../commonware/attacks/tests/votes_blame.rs)</sup> In FIPS 204's deterministic mode, the nonce is derived from the key and the message, and signing again reproduces the same bytes with no state kept.

Side-channel attacks, and fault attacks most of all, are harder to mitigate when signing is deterministic (FIPS 204, section 3.4). The adapter puts several measures in place against faults. [Groot Bruinderink and Pessl, 2018](https://eprint.iacr.org/2018/355) show that the key can be extracted from one faulty signature and a correct one that share a nonce. The same paper shows that a check after signing defeats the faults that make a signature invalid, but does nothing against a fault in the sampling of the nonce (section 6). In response, the adapter remembers its latest signatures and returns a remembered one instead of signing the message again. With that memory switched off, the key falls to 34 of 200 persistent faults on one bit of the nonce.<sup>[measured](../../commonware/attacks/variants/votes-unremembered.out)</sup> Against faults that leave a signature valid, the adapter adopts another of their countermeasures (section 6): it computes each new signature twice and compares the results. Finally, it verifies each signature before sending it. If the two results differ or the check fails, nothing is sent and no vote key of the process signs again. Skip the comparison and 13 of 200 transient faults extract the key through valid signatures;<sup>[measured](../../commonware/attacks/variants/votes-uncompared.out)</sup> skip the verification and 169 of 200 persistent faults in $`\mu`$, the digest of the message that the signature binds, do the same.<sup>[measured](../../commonware/attacks/variants/votes-unverified.out)</sup> These measures miss one kind of fault. It is persistent or injected twice, corrupts both computations in the same way, leaves the signature valid, and strikes a message that the adapter no longer remembers, as after a restart. Out of 200 such faults, 34 reveal the key.<sup>[measured](../../commonware/attacks/tests/votes_faults.rs)</sup>

### Binding votes to the committee

The validator set evolves. A committee holds office for a *term* of one or more epochs. The *turn* is the term's last block, and its header names the next committee. A vote's signature covers $`\mathsf{dom} \parallel i \parallel \text{subject}`$, with $`i`$ the signer's index and the *domain* $`\mathsf{dom}`$ the digest of the header that named the committee. The binding confines a vote to one chain, one committee and one index. Votes do not grow, each header gains two digests of 48 bytes, and the binding makes it possible for a [client to skip epochs](committees-and-clients.md).

### Certificate format

A list is a bitmap over the $`N`$ members in which exactly $`T`$ bits are set, followed by the $`T`$ signatures of those members, in order. Verifying each signature individually, and summing nothing, leaves rogue-key attacks without a target and makes a proof of possession unnecessary. A validator that registers a copy of a key belonging to someone else silences itself, as the index in each vote bars it from using the owner's signatures.<sup>[measured](../../commonware/attacks/variants/votes-no-index.out)</sup> A copy of a key that was offered for a change of members can still [make its holder offer a new one](../../specs/simplex-terms.md#3-the-state-and-the-test-of-a-block), so the rule that admits members must continue to tie each key to its member.

## Security

The adversary controls the network, can delay messages by any amount, and may corrupt validators at any time. We assume nothing about corruption except that each committee has at most $`f`$ faulty members (8 of 25). A member is faulty if the adversary generated or read its key, or if the member signed two conflicting votes, as can happen when a validator is restored from an old disk.<sup>[measured](../../commonware/attacks/tests/epochs/restores.rs)</sup> All other keys are *unread*, never seen by the adversary. Committees change from term to term, so over its life a chain goes through many vote keys, all of which the bound counts.

**Theorem.** Let Simplex run with one view per leader, no early vote by the next leader, and full validation of each block before the notarize vote. Let an epoch span at least two heights, and let $`N_{\mathsf{keys}}`$ be the number of honest vote keys over the lifetime of the chain. While the corruption assumption holds, finalized blocks form one chain, and no honest node or client that starts from genesis or a finalized turn accepts any other block, except with probability at most

```math
N_{\mathsf{keys}} \cdot \mathsf{Adv}^{\text{EUF-CMA}}_{\text{ML-DSA-65}} + \mathsf{Adv}^{\text{coll}} .
```

The collision term is the probability that two of the 48-byte digests of headers, committees and bodies collide.<sup>[Lean](../../lean/Consensus/Statement/Items.lean#L63 "Consensus.Items.Safety, Consensus.itemSafety")</sup> The same bound holds for two accepted headers on no common chain if validators keep a journal against conflicting votes and faulty is taken to mean only that the adversary made the key or reads it at any time, with a lost journal counted as a read.<sup>[Lean](../../lean/Consensus/Kept/Main.lean "Consensus.Kept.usual")</sup>

The proof splits into two parts. In the first, a list is *passing* if it holds $`T`$ signatures that all verify. Suppose no signature is forged and no two digests collide. Then any signature under an unread key in a passing list was cast by that key's owner. Two passing lists have $`2T - N = N - 2f \gt f`$ signers in common (9 at 17 of 25), at least one of whom followed the rules. Such a validator notarizes one block per view, so no view has two notarized blocks. As it finalizes only blocks it has seen notarized, the finalized block of a view is that view's notarized block. It never signs both finalize and nullify in one view, so no finalized view is ever skipped. Honest votes go to a later block only if its parent is notarized and each view since the parent's has a certificate of nullify votes, and by that rule no later block can get around the finalized one. An epoch starts on the finalized last block of the previous epoch, and at a turn, the handover from one committee to the next, the argument begins again from the one finalized header that names the incoming committee.

In the second part, the reduction guesses which key the forgery will be under, embeds its challenge key there and generates all the others itself. It can hand those keys to the adversary as their owners are corrupted, and so adaptive corruption costs nothing beyond the guess. The factor in the bound is the usual [loss for many keys](../across/margins.md): 4.6 bits for 25 keys, and more for each term in which the committee draws fresh keys. We are not aware of a tighter reduction. The reduction runs the adversary once, without rewinding it or programming a hash, so the bound also holds against quantum adversaries, with each term taken at its quantum value.<sup>[proof](../../proofs/adaptive-seed.md)</sup>

Nothing in the proof involves a timer or a rule for choosing leaders. Hence safety is unaffected by the wrapper of announced lists from the [section on costs](#costs), in which a validator announces that it has a list instead of forwarding it and which may delay lists. The same holds for a seed for drawing leaders, even a broken one. In both cases the adversary was already free to choose the input.

### Accountability

If two passing lists under one domain, in other words under one committee, are on conflicting votes of one view, both signatures of at least $`N - 2f`$ validators appear across the pair.<sup>[Lean](../../lean/Consensus/Statement/Game.lean#L236 "Consensus.Accountable, Consensus.accountable")</sup> Outside an event of probability bounded in the theorem, no validator that followed the rules and whose key is unread can be framed.<sup>[Lean](../../lean/Consensus/Statement/Game.lean#L204 "Consensus.Safety, Consensus.safety")</sup>

Not every fork leaves such a pair. Finalizations in different views contain none, yet the nullification of the skipped view, taken with the first finalization, pins down as many signers.<sup>[measured](../../commonware/attacks/tests/votes_restores.rs)</sup> Consider a term in which fewer than $`T`$ members list keys the adversary made or at any time reads, and where no header is accepted on fewer than $`T`$ [attestations](committees-and-clients.md), signed statements that the header is final. Except with the probability bounded in the theorem, a fork in this term leaves evidence: two lists checked by nodes, clients or voters whose own keys stay unread hold evidence against $`N - 2f`$ members. The lists can end up with different parties, who must preserve them and gather them in one place. With $`T`$ such keys a fork can leave no evidence.<sup>Lean: [the evidence](../../lean/Consensus/Forensic/Main.lean "Consensus.Forensic.forksName"), [a fork with none](../../lean/Consensus/Forensic/Witness/Runs.lean "Consensus.Forensic.Witness.lost")</sup> Statements other than votes contain no such pair. Members also attest that a header is final, and a second kind of evidence addresses such attestations by singling out at least $`N - 2f`$ signers of two rival turns within one term.<sup>[proof](../../proofs/simplex-terms.md#5-attestations)</sup> In threshold BLS, conflicting votes convince no outsider, for anybody with a quorum of partial signatures can compute the others.

### Formal verification

The Lean proofs of the theorem and of the evidence against double voters are set in a game where the adversary controls the network, the leaders and the clock, and can corrupt keys at any time. Their hypotheses are that ML-DSA-65 and the hash meet their security notions, and that Commonware's crates and the application follow the voters' rules, which [the interface](../../specs/commonware-interface.md#4-the-voters-rules-in-the-proof-of-finality) maps onto lines of the crates. A node that follows the [specification of terms](../../specs/simplex-terms.md) over such a consensus engine obeys the remaining rules of the game. This claim has a paper proof, under assumptions about the node's stores and its operator.<sup>[proof](../../proofs/simplex-terms.md#2-a-node-plays-the-game)</sup> Key generation, signing, the erasure of a key from disk and liveness are not part of the Lean proofs.

Simplex has [other settings](../../specs/commonware-interface.md#the-other-settings). They are handled by [a second game](../../lean/Consensus/Statement/Wide.lean), with each one configured identically at all honest validators, on the condition that a lost or restored journal and a second process under one key are classed as corruption. One of these settings checks the block only after the notarize vote, and it needs a format that fixes the block's context, which the formats of this note do not. Journal pruning is absent from the second game, and neither game contains Commonware's wrapper for coded blocks.

A light client runs a small core written in Rust to check lists, headers and evidence. The core is [translated to Lean](../methods/formal-methods.md), and a refinement proof shows that it agrees with the functions of the theorem, save that the client rejects more. One example is a list of more than $`T`$ signatures.<sup>[Lean](../../lean/ties/Refine/Chain)</sup> Like the code, the Lean model of ML-DSA verification underlying these proofs never reads more than 256 bytes of the hash stream while drawing a signature's challenge polynomial. Model and code both reject a signature whose challenge would need more bytes, and the safety bound in the model holds [for a limit of any size](../../lean/Consensus/Main.lean#L27 "Consensus.standardSafety") ([bounds in Lean](../../lean/BOUNDS.md#s4)). The adapter has no proof of this kind. Validators run a faster implementation of the check, and [tests](../../commonware/scheme/tests/scheme.rs) confirm its agreement with this core.

## Costs

### Computation

ML-DSA has no batch verification, but a committee stays in office for a long time, long enough that verifiers expand each key once. With the key expanded, one verification comes in at 30 µs in the portable code that the chain runs, and vector kernels verify a list of 17 in 0.086 ms.<sup>[measured](../../benchmarks/designs/list-certificate.md)</sup> Producing a vote, which is signed twice to guard against faults and verified before sending, finishes in 0.6 ms in the portable code. ([Note 000003](../../../000003-fast-mlkem-mldsa/README.md#implementation-and-performance) signs once in 33 to 42 µs on a core of the same kind.) The table sets the work on a certificate of 17 votes next to the corresponding work under BLS.<sup>[measured](../../commonware/sim/costs.txt)</sup>

| | List | Threshold BLS |
|-|-|-|
| Check a certificate | 0.5 ms | 0.9 ms, for one pairing check |
| Form a certificate from votes | 0.5 ms | 2.8 ms to check and interpolate, or 5 ms with its seed |

An invalid vote adds no work to a list but sends a BLS batch back to the beginning. A different ML-DSA library is slower, at just under four times our time.<sup>[measured](../../commonware/sim/costs.txt)</sup> Processor time is therefore not the bottleneck.

### Bandwidth

The bottleneck is bandwidth. In Commonware's Simplex a validator forwards both certificates of a view, the notarization and the finalization, to all $`N - 1`$ peers. For 48-byte certificates the traffic is small. For lists at 25 validators it reaches 2.7 MB per view at each validator.

That flood goes away under a wrapper, although cheaters [can still draw lists](announced-lists.md#limits). A validator no longer forwards a list. It [announces](announced-lists.md) that it has one and sends a peer just the votes that peer does not have. In a run without faults, the traffic is reduced to the votes themselves, two to each peer, adding up to 159 kB.<sup>[computed](../../code/calc/chain/sizes.py)</sup>

The notarize vote in particular can barely get smaller: a lower bound shows that [little of the notarize half can be saved](../../proofs/lower-bounds/votes.md). The bound looks at links whose delays are nearly equal, and at a validator that counts only standard signatures and accepts a block one delay after the votes, whichever $`f`$ peers fall silent. With all peers active, such a validator must get a new signature from each peer other than the leader. Were it able to do without one of them, it would accept just the same with that peer and $`f`$ others silent, when only $`T - 1`$ validators have voted. For 25 to 100 validators these signatures carry at least 96% of the bytes of plain ones. This holds except with probability near $`2^{-40}`$, not counting errors made by the rule itself. The proof applies to both signers of FIPS 204 and models SHAKE256 as a random oracle queried classically. It needs anything that seeds the nonces to stay inside the signer, and a peer to sign at most $`2^{10}`$ times between proposal and acceptance. For the deterministic signer, keys must also be independent and held by one peer each, and only messages that were not signed before the proposal count.<sup>[proof](../../proofs/lower-bounds/votes-stock.md#3-one-hop), [computed](../../code/calc/bounds/votes.py)</sup> For finalize votes, the question of a bound is unresolved.

### Simulation of a complete chain

The simplest complete chain puts together lists, the wrapper, post-quantum links and round-robin leaders. These leaders rotate in a fixed order and have no need of a seed. Such a chain contains no classical signature.

Our runs used the published crates on a simulated network with 50 ms, 1 Gbit/s links, two cores for each validator, and a clock that advances by the measured time of each operation. In these runs, as in those of BLS, validators tested each block in full before the notarize vote, matching the assumption of the theorem above. The [simulator](../../commonware/sim/README.md) makes the same simplifications on both sides. Storage was kept in memory, and no time was charged for the disk or for the kernel's network stack. BLS shares came from a dealer, each run covered one epoch, and signature work ran without a thread pool for both schemes. The links were lossless and retained Ed25519 identities. They did not [shrink idle windows](../../benchmarks/commonware.md#congestion-window-reset-after-idle): Linux's TCP by default restarts slow start after an idle period, and this favours whole lists on large blocks across regions.

Our baseline is threshold BLS with its seed: at 25 validators it produced 7.9 blocks per second and finalized them in 182 ms. Announced lists match it on 1 Gbit/s links and are somewhat slower on narrow ones, and whole lists drop further behind as validators are added.

A table cell gives our figure divided by the BLS figure; 1.03, for example, means three percent more. Bytes and processor time refer to one validator and one block. *Whole* lists are forwarded to all peers, which is what Commonware's Simplex does. *Announced* lists are routed through the wrapper.<sup>[measured](../../benchmarks/commonware.md)</sup>

| Validators, block | Lists | Block rate | Time to finality | Bytes | Processor time |
|-|-|-|-|-|-|
| 25, 100 kB | announced | 1.03 | 0.96 | 2.4 | 0.43 |
| 25, 100 kB | whole | 0.94 | 1.08 | 27 | 0.64 |
| 25, 1 kB | announced | 1.08 | 0.92 | 12 | 0.41 |
| 25, 1 kB, 100 Mbit/s | announced | 0.94 | 1.04 | 12 | 0.41 |
| 50 in five regions, 100 kB | announced | 1.04 | 0.95 | 3.5 | 0.44 |
| 50 in five regions, 100 kB | whole | 0.79 | 1.33 | 92 | 1.00 |
| 100, 100 kB | announced | 1.04 | 0.92 | 5.2 | 0.44 |
| 100, 100 kB | whole | 0.42 | 2.71 | 297 | 1.7 |

At 1 Gbit/s announced lists match BLS in speed, and we read nothing more than that into their small lead. Timing explains it. A validator verifies each vote on arrival, and little is still to do when the quorum is complete. BLS with its seed begins 5 ms of interpolation and pairings right at that moment, and this makes up for the longer messages of lists.

Narrow links slow lists down somewhat. The votes contribute a fixed number of bytes to a block, and the smaller the blocks, the larger the ratio of bytes. The growth is steepest for whole lists, which at 100 validators send 297 times the bytes of BLS and make blocks at below half its rate.

When blocks are 100 kB, threshold BLS without a seed produces blocks at the rate of announced lists, to about one percent.<sup>[measured](../../benchmarks/commonware.md#throughput-and-latency-by-committee-size)</sup> The first row (25 validators, blocks of 100 kB, announced lists) went through two other checks:

- Swapping in [the slower ml-dsa crate](../../benchmarks/commonware.md#core-count-and-ml-dsa-implementation) brings the block rate down to 1.00 and processor time up to 0.88.
- [Runs on the real clock](../../benchmarks/commonware.md#accuracy-of-the-simulated-clocks) reproduced the ratios of rate and finality and put processor time at about 0.5.

With our runs confined to one epoch, BLS sends none of the messages that reshare its group key for a new committee.

[Yu et al., 2026](https://arxiv.org/abs/2606.14404) (sections 1 and 5) report that latency doubles at 50 nodes on a real wide-area network when ML-DSA-65 takes the place of BLS in another Simplex variant, one that forwards its certificates. Fed their table of delays, [our simulation](../../benchmarks/commonware.md#five-regions) gives whole lists a ratio of 1.33 in time to finality at 1 Gbit/s and no slowdown at 10 Gbit/s, both smaller than their factor. That comparison does not test their figure. Our simulation has blocks of 100 kB, and they ran a different code base under rising load, with erasure-coded blocks reaching 50 MB.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-bytes-dark.svg">
  <img src="../../figures/chain-bytes.svg" width="640" alt="Bytes of votes and certificates that a validator sends for each block against the number of validators, for threshold BLS with its seed, Ed25519 lists, whole lists and announced lists.">
</picture>

**Figure 2.** Per validator, bytes from forwarded whole lists scale as $`N^2`$ and bytes from announced lists as $`N`$. With 100 validators, announced lists send less than whole lists of Ed25519 votes.

## Limits

With long-lived keys, the bound of $`f`$ must hold indefinitely for each past committee, as enough read keys of an old committee could sign a fork in its past.<sup>[Lean](../../lean/Consensus/Witness/Control.lean#L145 "Consensus.Witness.Control.noErasure"), on four members</sup> For headers that $`T`$ members attest as final, [a key for each term](committees-and-clients.md) lifts this requirement: it is enough for the bound to have held until $`f + 1`$ members had erased keys that the adversary had not read. Because an erased key must not return, a node [hashes its fresh bytes with its key store's record](../../specs/simplex-terms.md#4-what-a-node-keeps) when it draws the next one. A list of finalize votes [needs the bound indefinitely](../../commonware/attacks/tests/epochs/old_keys.rs) all the same.<sup>[Lean](../../lean/Consensus/Witness/Control.lean#L177 "Consensus.Witness.Control.lateFinalization"), on four members</sup>

In the absence of a seed, leaders follow a public order. In the simulation, an outsider brought the chain to a standstill by flooding each leader as its turn came. When a seed chose the leaders, the chain kept about four fifths of its rate at 25 validators, as long as a leader's block left before the flood arrived; at 64 validators it did not, and no block became final.<sup>[measured](../../benchmarks/commonware.md#faults)</sup> These runs drew leaders from the seed of the baseline. [Varve](../seeds/varve.md) gives lists a seed from hashes, Shamir sharing and ML-KEM, and no stored row measures it under the flood ([a test](../../commonware/sim/tests/runs.rs) does at 10 validators).

On its way to the newest block, a newcomer must read lists. A validator that starts a minute late with an empty store fetches each past block and its certificate. The runs had 37 validators. With blocks of 100 kB the late validator read 101 MB for 444 blocks, and with blocks of 1 kB it read 66 MB for 566. Under BLS the figures were 52 MB for 430 and 1.4 MB for 516. Under both schemes it caught up with the newest block after 5.1 to 6.4 s.<sup>[measured](../../benchmarks/commonware.md#a-validator-that-starts-late)</sup>

Storage can make do with fewer lists. Headers point to their parents by digest, and through this link one list covers all earlier blocks. A node may keep and pass on one list in 128, say, as well as each turn with its attestations and keys. In a network of 100 validators, a newcomer reading one list every 128 small blocks fetches about 20 MB for 10,000 blocks of 256 bytes (BLS needs 2.6 MB), with no new cryptography. Reading one list for each block would push this to 2.2 GB.<sup>[computed](../../code/calc/chain/beside.py)</sup>

A list of 17 occupies 39 packets and a vote three. Since TCP withholds a message until its last packet arrives, one lost packet delays a list far more than a vote. The simulator models loss, and recovery and window work as in Linux. One set of runs used blocks of 1 kB, CUBIC (TCP's usual congestion control) and a loss rate of 0.1%. In them, whole lists achieved 3.2 blocks per second with 25 validators and 2.4 with 37. BLS with its seed ran at 9.0 and 8.7, and announced lists held their speed (9.5 and 9.4). At a loss rate of 1%, announced lists ran at 5.7 and 5.6 and whole lists at 0.9 and 0.4, with BLS at 8.1 and 7.8. Large blocks hurt all the schemes. With 100 kB blocks, 0.1% loss and 25 validators, BLS ran at 5.4, announced lists at 4.8 and whole lists at 2.5. At 1% a block outlasted the leader's timer of 1 s: BLS dropped to 0.4, and lists to next to none.<sup>[measured](../../benchmarks/commonware.md)</sup> The real Linux TCP stack was also tried, with traffic shaped like a view that uses whole lists. Under BBR a view lasted 160 ms at 0.1% loss and 306 ms at 1%. Under CUBIC it lasted 351 and 1,003 ms (133 ms without loss).<sup>[measured](../../commonware/sim/tcp.txt)</sup> Shorter signatures help proportionally. Lists of Falcon-512 signatures, which aim at a lower level than ML-DSA-65, are a fifth of the size, and have been [tried in Commonware's alto](https://github.com/commonwarexyz/alto/pull/208).

Cheaters who show their votes to a single validator force the others to fetch the list from it. In a run with eight such cheaters the chain made 6.2 blocks per second, and the figure for BLS with round-robin leaders was 8.0.<sup>[measured](../../benchmarks/commonware.md#faults)</sup>

Under a fixed rotation, $`f`$ corrupt leaders in a row can force $`f`$ timeouts by voting without ever proposing. Eight such leaders stalled finalization for 8.5 s. When leaders were drawn instead, the pause lasted 3.3 s at 25 validators and 4.4 s at 37.<sup>[measured](../../benchmarks/commonware.md#faults)</sup> The proved bound for crashed leaders is $`f`$ timeouts.<sup>[proof](../../proofs/simplex-progress.md#3-one-epoch)</sup> The bound with cheaters appears in the paragraph on liveness below.

Simplex works by counting votes. Stake can come in only through an assumption that bounds the number of faulty members.

Liveness has a separate proof, which assumes timely and authenticated links. An engine runs on lists as it would on ideal certificates of the same lengths. Its liveness transfers accordingly, under timers that allow for longer messages. Under stated timing rules, once the nodes have fetched whatever they missed in earlier views of the epoch, one of two consecutive honest running leaders finalizes its block, so $`2f + 2`$ views are enough. This first stretch can have a long bound unless a node holds all early certificates for its next epoch, which the code does not keep against a corrupt member. An implementation is assumed to follow these rules and timings.<sup>[proof](../../proofs/simplex-progress.md#3-one-epoch)</sup> Under the wrapper, liveness [needs more rules, a premise about the first holder's answers, and timers that grow with the committee](announced-lists.md#limits).<sup>[proof](../../proofs/relay-progress.md)</sup>

## Related work

Commonware has a second engine, in which validators sign the digest of the application's state at each height and every node assembles certificates for itself. That engine can use the same scheme, each height bringing in $`N - 1`$ signatures, and a [pull request](https://github.com/commonwarexyz/monorepo/pull/5183) to Commonware's repository takes this approach. [Others](commonware.md#related-work) have also used lists of ML-DSA or Falcon votes under Simplex.

The [compact certificates of Micali, Reyzin, Vlachos, Wahby and Zeldovich, 2021](https://eprint.iacr.org/2020/1568) present a small random sample from many signatures, thereby proving a lower count than the prover holds. A certificate of votes has no such margin to exploit. It needs to prove $`T`$ votes and cannot count on more, because $`f`$ validators may be silent. Attestations of a header's finality do leave such a margin. After a hash tree has bound the signatures, a client can [sample them](committees-and-clients.md#alternatives) for a recent header.

Most of our designs for [shorter votes](obstacles.md#shorter-consensus-votes) sacrifice at least one of the threshold, robustness, liveness, standard signatures and evidence, and the ones that preserve all of them save half of the bytes at best. Consensus needs a list on every message, whereas [Nilas](../test-skipped/nilas.md) needs one only once, to certify a short-lived key.

Each component has a precedent. Deterministic signing, which lets runs be repeated, appears in the same Commonware [pull request](https://github.com/commonwarexyz/monorepo/pull/5183). Having votes name their chain or committee is common practice. Ethereum signs under a [domain](https://ethereum.github.io/consensus-specs/specs/phase0/beacon-chain/) computed from the fork version and the digest of the genesis validators. GRANDPA includes a [counter of the authority set](https://docs.rs/sp-finality-grandpa/latest/sp_finality_grandpa/) in what it signs. In [Lie and Marsh, 2026](https://arxiv.org/abs/2609.24689) (section 2.2, requirement Q3), a vote must bind its epoch and committee. In our design the domain binds the header of the turn in which the committee was named.

In CometBFT, [proposers](https://docs.cometbft.com/v0.38/spec/consensus/consensus) take turns as well, following a fixed rotation weighted by voting power. Commonware's [chain of Falcon votes](https://github.com/commonwarexyz/alto/pull/208) is built like the simplest chain above, but uses whole lists instead of the wrapper.

Stored lists can be shortened by a proof made after the fact. In this way [zkBridge](https://arxiv.org/abs/2210.00264) (Xie et al., 2022, sections 3.2.2 and 6.1.2) proves batches of headers and [Geode](https://eprint.iacr.org/2026/2739) proves stored ML-DSA signatures. In our setting, the validator whose turn it is could substitute an [aggregate](../aggregate/aggregate.md) for a stored list after finality, outside the voting path. At its smallest parameters a [two-layer aggregate](../aggregate/moraine-two-layer.md#performance) for up to 256 validators occupies 59 to 60 kB,<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> close to the length of 18 signatures. The aggregate breaks even with a list at 26 validators and is shorter from 27 onward. It depends on the premises of the proof system, and it offers no evidence of double votes. In [DFINITY Team, 2022](https://eprint.iacr.org/2022/087) (section 5.8), one finalization extends to the block's ancestors as well, in the same way that one list here covers all earlier blocks.

## Files

[Specification](../../specs/simplex-lists.md), [proof](../../proofs/simplex-lists.md), [Lean statement](../../lean/Consensus/Statement), [code](../../commonware/scheme), [benchmarks](../../benchmarks/commonware.md).
