# Security of committees and clients without a group key

Set out here are the rules that keep short-lived vote keys safe on a chain that has no group key, the attack that each of them wards off, the bounds that every such design is subject to, and the number of bytes a client reads in order to follow the committee.

The page is written in support of the note [Committees and clients without a group key](../ideas/chain/committees-and-clients.md). There are $`N = 3f + 1`$ validators and $`T = N - f`$. Values written with semicolons between them correspond to $`N`$ = 25; 37; 64; 100, for as many of them as are given. A kB is 1,000 bytes. The command `python3 code/calc/chain/clients.py` prints the computed figures, labelling them with the names of their rows.

## Protocol rules and the attacks they prevent

Members sign votes with a vote key, under a *domain* equal to the digest of the current turn. The handover to the next committee works by each member posting its next key on the chain. A *turn* comes into force as soon as $`T`$ members attest it, following which members erase their old keys. The rules are the ones in the [specification](../specs/simplex-terms.md). For each rule, the table shows what breaks when it is omitted. At worst, with no forgery and no collision, two trusted headers fork, or evidence is accepted against an innocent member. Eight rows (the domain in each signature, the stop at a turn, the start of an epoch, the two on erasure after a term, the two on the attestations of a turn, and the index) come with a run in the [Lean game](../lean/Consensus/Witness/Control.lean), on a toy suite with four validators. The game leaves the other rows open. On a model of the specification with real ML-DSA-65 signatures, two scripts ([rules](../code/calc/security/attacks-lists-terms-rules.py), [limits](../code/calc/security/attacks-lists-terms-limits.py)) play those rows twice, once with the rule in force and once without it. The row on final blocks is played not by these scripts but by [a test of the nodes](../commonware/epochs/tests/clients.rs), under its rule. The rules on stores are tabulated [elsewhere](../proofs/simplex-terms.md#7-what-the-premises-and-rules-are-for).

| Rule | What breaks without it |
|-|-|
| Each signature names the domain | Votes cast on another chain count here. So does [a post of an earlier term](../code/calc/security/attacks-lists-terms-rules.py) under a carried key, which seats a key that its member has erased. |
| The domain is the digest of the turn, and not of the committee alone | Two last blocks on one parent can name the same committee, and, where keys last across turns, a committee can return byte for byte after one member joins and leaves. Both then share a domain. Above two last blocks, votes and posts count twice, which matters once honest members enter the skipped one, after an early leak or on entry by finalization; on a committee that returns, old approvals seat a stolen key and old posts install erased ones ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| A committee stops at its turn | It goes on voting alongside its successor, and a party that does not test the header's domain [takes both blocks](../lean/Consensus/Witness/Control.lean#L103 "Consensus.Witness.Control.noStop") |
| An epoch starts on an accepted header | A quorum builds on a block that never became final |
| Old keys are erased | Keys that leak after their term attest a rival turn |
| $`f + 1`$ members erase | After $`f`$ erasures, $`T`$ keys remain |
| A turn takes attestations | $`f`$ old votes, the $`f`$ corrupt keys and one late key [finalize a skipped block](../lean/Consensus/Witness/Control.lean#L177 "Consensus.Witness.Control.lateFinalization") |
| A turn takes $`T`$ of them | $`f + 1`$ late keys attest any header |
| The signer's index is signed | Evidence passes against a member that lists another's key, which the security game counts as good and the specification as corrupt |
| Blocks are not tested for repeated keys, except on a chain with [proved lists](../specs/proved-lists.md) or [the option on addresses](../specs/simplex-terms.md#1-parameters) | A cheater copies an honest post from gossip, posts it first and bars the honest key ([play](../code/calc/security/attacks-lists-terms-rules.py)). A proof of ownership would cure this griefing, at one more signature a key. A node does refuse to approve a running key under another name, so if a turn seats a posted copy of an offered key and does not list this key for its holder, the holder must offer a new one. The two exceptions add this signature, without which the copy still bars an honest post, and there [a search on addresses](../specs/proved-lists.md#6-limits) of about $`2^{64}/m`$ hash calls can still keep one of $`m`$ honest posted keys out of the next committee<sup>[measured, scaled](../code/calc/security/attacks-proved-lists-addresses.py)</sup> |
| A post is signed by the current vote key under the current domain, and the first one counts | One copy of a long-term identity key takes the member's place at each turn, with no approval ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| The secret is stored before the post leaves | A crash leaves a listed key that nobody holds ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| With no post, the old key is carried | More than $`f`$ members without a key end the chain for good, since no later turn can become final. Dropping them instead lets censors pack the committee ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| At most $`f`$ keys are carried, counted as the same key at the same identity | With no cap, nobody need erase. If a member keeps each key that the committee lists under any name, a cheater keeps an honest key alive by listing it. Beside $`f`$ carried keys, later reads then attest a rival turn, unless the cap counts this key too ([played](../code/calc/security/attacks-lists-terms-rules.py) among four members) |
| A member erases and enters in one write, on $`T`$ attestations | A lagging member that was shown a late rival keeps the rival's key and drops the one that the true turn lists ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| Only a higher turn clears the note that a key may have voted | $`T`$ exposed keys attest a header at the height of their term's turn, and a member that was never broken into halts, returns to this term on an empty chain store and votes twice ([played](../code/calc/security/attacks-lists-terms-limits.py); [the nodes](../commonware/epochs/tests/entry.rs) keep the rule) |
| A block is final only under a finalization of the running epoch that stands on it or above it | $`T`$ keys of an ended term show a lagging member a finalization of their epoch on a rival block of the next term. The member attests that block under its fresh key, and beside $`f`$ corrupt members a client takes the rival.<sup>[sketch](../proofs/simplex-terms.md#7-what-the-premises-and-rules-are-for)</sup> In [a test](../commonware/epochs/tests/clients.rs) among seven members with five old keys, the member attests the turn alone, halts and holds no old key |
| A member attests one header a height | A misled member signs two rival headers, though the rival stays at $`T - 1`$ attestations ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| A node that meets $`T`$ attestations against its own chain starts again on an empty chain store, and keeps its key store | It signs data of the false branch under the true domain, and $`f`$ corrupt signatures make a list of $`f + 1`$ ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| No member erases on a timer | Delay alone leaves $`f + 1`$ members without a key ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| A node takes one block at a height, so a conflicting finalization shown later changes nothing | One late forgery halts every node that has passed the height ([play](../code/calc/security/attacks-lists-terms-rules.py)) |
| Vote keys stay out of backups | A copy keeps the window open: copies at $`f + 1`$ members beside $`f`$ corrupt ones attest a rival turn ([play](../code/calc/security/attacks-lists-terms-rules.py); [test](../commonware/epochs/tests/clients.rs)) |

### Strict entry

The guarantee on late exposure ([Corollary 3 on lists](../proofs/simplex-lists.md#3-the-theorem)) holds for a party that passes turns on $`T`$ attestations. A validator that entered a term with the finalization as its only basis could be drawn onto a rival turn as soon as one key leaks late beside the $`f`$ corrupt ones. A next committee made up of such validators, as can happen after a change that shrinks it, would let the false branch [continue](../code/calc/security/attacks-lists-terms-rules.py). Under strict entry, if at most $`f`$ members were faulty until $`f + 1`$ unexposed members had erased, the misled members and the stolen keys add up to at most $`T - 1`$, since the $`f + 1`$ who erased are neither, and so no honest validator signs under a false domain.<sup>[proof, Theorem 5](../proofs/simplex-terms.md#4-from-one-term-to-the-next)</sup>

### Erasure in code

Unless the secret is held in one allocation that is wiped on drop, an erased seed may persist in the running process's memory.<sup>[measured](../commonware/scheme/tests/wiped.rs)</sup> [`store.rs`](../commonware/epochs/src/store.rs) enforces this with a test that seeds stay put when they are moved.

### Late key generation, and empty places

A member puts off generating its next key until a change is recorded or a forced turn is imminent. This way, a disk image taken early in a long term contains no next key ([play](../code/calc/security/attacks-lists-terms-rules.py)), and the theorem needs no change.

An alternative rule would leave a member's place empty if two different posts for it showed up. A thief that has read a member's disk then empties its place with a second post. Empty places cannot post again and pile up over the terms, and $`f + 1`$ of them bring the chain to a permanent stop ([play](../code/calc/security/attacks-lists-terms-rules.py)). Absent that rule, the same thief holds on to the places if it is first to post.

### Censored posts

By dropping a victim's post, an adversary in control of block contents can make the key it has read carry over. After $`f + 1`$ of these reads in different terms, it drops $`f + 1`$ posts, leaving no valid turn, and the term continues with too many exposed keys ([play](../code/calc/security/attacks-lists-terms-limits.py)). This attack shows that reads keep to their terms only if each honest post becomes final before posts close, an assumption about progress ([Lemma 12](../proofs/simplex-progress.md)), and if recovery comes from outside.<sup>[proof, Corollary 6](../proofs/simplex-terms.md#4-from-one-term-to-the-next)</sup>

### Cost of one turn

A member sends its post and its attestation to each peer, a total of at least 208; 313; 547; 860 kB, because a post is resent until it is final. Inside blocks, the post and the entry account for 182; 269; 465; 727 kB when names are 48 bytes long. Set against this, a quorum of dealers' logs in [Commonware's BLS resharing](https://docs.rs/commonware-cryptography/2026.10.0/commonware_cryptography/bls12381/dkg/feldman_desmedt/index.html) is 71; 152; 449; 1,088 kB, for public keys of 96 bytes, Ed25519 identities and an acknowledgement from each player.<sup>[computed](../code/calc/chain/clients.py)</sup>

## The long-range bound

*Claim.* Let a verifier be a function of a fixed anchor, a message and a certificate. Assume also that $`T`$ members of a committee, with the others silent, can hand the chain over to any admissible successor using inputs that anybody can produce, and that a successor under the adversary's control is admissible. An adversary that acquires the states these members held before the change, and the messages sent up to the change, then forges for every later epoch.<sup>[proof](../proofs/chain-bounds.md#1-the-long-range-bound); [Lean](../lean/Consensus/Bounds/Main.lean#L7 "Consensus.Bounds.longRangeForges") for the replay of one given run with all coins fixed</sup>

*Argument.* Starting from the stolen states, the adversary executes the honest protocol with fresh coins and a successor it operates, treating the other members as silent. The certificate the verifier receives is one from an honest run. The designs accordingly escape the bound by each breaking one hypothesis: erasure puts the states out of reach, a checkpoint shifts the anchor, and a trusting period equips the verifier with a clock. Within the claim's scope are threshold BLS with resharing, a long-term threshold ML-DSA key, lists, and proofs about lists. The claim corresponds to costless simulation in proof of stake, where [[Daian, Pass and Shi, 2019](https://eprint.iacr.org/2016/919)] prove the same bound: lacking additional trust, a joining node cannot distinguish a real history from one simulated by a majority of an old committee that was later corrupted. The two differ in what they reach. Old shares of a long-term key sign for all epochs at all clients. Old vote keys affect only parties still short of the end of their term.

[chain-bounds.md](../proofs/chain-bounds.md) proves the bound and three related bounds:

- For a path of $`j`$ signatures across $`u`$ epochs, in which each key signs the next, some secret must live $`u/j`$ epochs. If keys last at most two terms, a step is needed at least every two terms, and a client's walk moves one step per term. The forward links of [skipchains](https://bford.info/pub/dec/chainiac.pdf) are subject to this, since their signers have to stay alive until the links are added (section 4.1).
- A certificate covering $`u`$ turns and naming $`a`$ signers of the first false turn is at least about $`u \log_2 (\binom{N}{a} / \binom{T}{a})`$ bits long, or 6; 9; 16; 25 bits per turn at $`a = f + 1`$.<sup>[computed](../code/calc/chain/clients.py)</sup> If a quorum may seat any successor, no proof of constant size over all turns can assign blame.
- A party cannot tell a restart from a silent rollback, so among $`3f + 1`$ members, with no bound on delays, no rule is live beside silent members, live after restarts and safe after rollbacks beside $`f`$ faulty members (see the section on restores below).<sup>[Lean](../lean/Consensus/Bounds/Main.lean#L14 "Consensus.Bounds.restoreRun, Consensus.Bounds.restore")</sup>

## Number of attestations required

A client may ask for any number $`a`$ of attestations in the range $`f + 1`$ to $`T`$. An adversary with $`a`$ keys of the term can then forge any header. Erasure by $`N - a + 1`$ unexposed members makes the list safe from then on, subject to the members faulty up to that point numbering $`f`$ or fewer: $`a - 1`$ keys survive. The Lean proof is for $`a = T`$, and Corollary 7 on terms deals with the other counts.<sup>[proof](../proofs/simplex-terms.md#5-attestations)</sup> Runs at $`N`$ = 4, 5, 6, 7 and 10 reproduce the counts at all values of $`a`$.<sup>[measured](../code/calc/security/adaptive-lists-old-keys.py)</sup> At $`a = T`$ the erasures needed number $`f + 1`$, and the cap on carried keys is compatible with that. At $`a = f + 1`$ they number $`T`$, which $`f`$ corrupt members together with one crash make impossible ([play](../code/calc/security/adaptive-lists-old-keys.py)). For a finalization, threshold BLS repeats the two counts, with partial signatures taking the role of votes: $`T`$ shares for any block, and for a skipped one $`f + 1`$ along with old honest partial signatures.

## Client costs

Sizes in the table are in kB, calculated from the formats used by [the core](../commonware/core/src).<sup>[computed](../code/calc/chain/clients.py)</sup>

| Form | First read | Later header | A turn |
|-|-|-|-|
| lists, fresh keys at each turn | 107; 157; 271; 422 | 56.5; 83; 143; 222 | 106; 157; 270; 422 |
| lists, long-term keys, one member replaced (not specified; with no erasure the bar of $`f`$ leaked keys stays for good) | the same | the same | 58; 85; 144; 224 |
| $`f + 1`$ attestations | 80; 117; 201; 313 | 30; 43; 73; 113 | [not sound for good](../code/calc/security/adaptive-lists-old-keys.py) |
| the same, if the committee's digest were a Merkle root and keys came by paths | 50; 73; 124; 192 | | |
| one hop by overlap, with keys by paths | | | 50; 73; 123; 192 |

### Following the chain

With lists, a follower reads every later header, and at one block every 0.6 s that amounts to 0.75; 1.1; 1.9; 3.0 Mbit/s. The total for a first read plus a walk over 200 turns is 21; 32; 54; 85 MB with fresh keys at each turn, or 12; 17; 29; 45 MB with long-term keys and one member replaced.<sup>[computed](../code/calc/chain/clients.py)</sup>

### Skipping by overlap

A client accepts a later committee when $`f + 1`$ members of a committee it trusts attest to it. In one hop, the number of replaced members can reach $`2f`$, but then each of the $`f + 1`$ who stay must sign. A list of $`T`$ leaves out $`f`$ members, so it is sure to hold $`f + 1`$ members of the trusted committee only if at most $`f`$ were replaced. The keys must outlive their committee for this, so skipping cannot be combined with erasure, and $`f + 1`$ keys of any committee that a client still trusts are able to forge every statement. CometBFT's rule insists on more than a third of the trusted set within the trusting period [[specification](https://docs.cometbft.com/v0.38/spec/light-client/verification/)]. The arrival time of a step must not renew the period. Otherwise a server can deliver genuine old headers slowly.

### Old heights

With parent digests, a header in an epoch of 18,000 heights costs 1.8 MB on average. If the body of a turn carries a Merkle root over all earlier header digests, a header is available through a path of 1.2 kB at height $`2^{25}`$, plus the header and one opening of that body.<sup>[computed](../code/calc/chain/clients.py)</sup> Whether to include the root is up to the application.

### Freshness

A client queries several servers and adopts the highest header that passes; a node joining Commonware does the same with $`f + 1`$ answers ([probe](https://docs.rs/commonware-glue/2026.10.0/commonware_glue/dkg/probe/index.html#discovery-solicit-and-sample)). Read from end to end, $`f + 1`$ answers come to 0.5; 1.1; 3.1; 7.5 MB,<sup>[computed](../code/calc/chain/clients.py)</sup> and to avoid that cost the client reads the heights first and then checks the highest. A height is free to claim, so $`f`$ false servers can still make it read up to $`f + 1`$ answers, one after another. A server must store each turn along with its attestations and keys, or clients below that turn cannot advance ([play](../code/calc/security/attacks-lists-terms-limits.py)).

### Succinct proofs

The client stores a 64-byte identifier. It is computed from the vote keys and appears in the record that names the committee. The size of votes and lists does not change. Anything that depends on the proof inherits the assumptions of the proof system (rung 4b, an assumption for which no reduction is known) and also its security level, equal to that of AES-128 against classical attackers. For quantum attackers the level is [not shown](../specs/proved-lists.md#6-limits), as the identifier is a function of the keys only. Voters verify the identifier before a turn is notarized. Even so, a quorum of faulty members, or the source of the client's first turn, can supply a false identifier that only someone holding the public keys detects, and double votes are not visible in a proof. Proofs that span many turns make the walk shorter, and [the long-range bound](#the-long-range-bound) applies to them in the same way as to the walk.

### Bridges

The carrying chain holds the other chain's committee in its state (50; 74; 128; 200 kB), and its voters verify each embedded header with the client's rule. An item is as large as a later header. Each turn must be carried in order and backed by $`T`$ attestations, because a bridge acts on what it observes and cannot be supplied with a fresh starting point.

### Sampled lists

A server claims to hold $`T`$ attestations and commits to them. The client checks a sample of these. The random-sampling light clients of [Bhatt, Shirazi and Stewart, 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol354-aft2025/LIPIcs.AFT.2025.31/LIPIcs.AFT.2025.31.pdf) work the same way, and they also sample without replacement (section 3.2). A sample gives the same assurance as $`f + 1`$ attestations. Hence it suffices for a header provided that no more than $`f`$ of the term's keys are exposed; for a turn it never suffices. After $`f + 1`$ erasures, $`T - 1`$ keys may leak, in which case a sample of $`j`$ lets a false turn through with probability $`\binom{T-1}{j} / \binom{T}{j} = 1 - j/T`$. Even with $`f`$ keys, a single false turn that gets through opens every subsequent header ([played](../code/calc/variants/sampled_list_toy.py)). If just $`f`$ members signed, the probability that every one of $`j`$ draws without replacement picks one of these members is $`\binom{f}{j} / \binom{T}{j}`$, which is below $`2^{-j}`$.

The commitment takes the form of a Merkle root whose leaves are the signatures themselves. It comes with the header and a bitmap of exactly $`T`$ distinct members, all before the draw, and the client tests the opening at position $`k`$ under the index and key of the $`k`$-th member named ([Table 1 on sampled lists](../proofs/adaptive-other-forms.md#4-locks-seeds-and-timelocks)). Bhatt et al. bind a bitmap of the claimed signers, depend on a short window, and explain what adaptive security would demand (sections 1, 3.1 and 7). In our model a bitmap alone is insufficient, because an adversary can read the sample, immediately corrupt the sampled members and then sign. An opening accordingly costs a signature, an entry and two paths, on a chain that computes the committee's digest from $`N`$ and a Merkle root over the entries, a step our specification does not take.

Each cell holds the number of openings, followed in brackets by their size in kB, or by the size of $`f + 1`$ attestations in the clear where that is smaller.<sup>[computed](../code/calc/chain/clients.py)</sup> The bits refer to the sample only, and the hash terms come in addition. The 10,000 row lies beyond the specification's limit of 1,024 members.

| $`N`$ | $`f + 1`$ with keys, kB | 64 bits | 128 bits | 192 bits | 256 bits |
|-|-|-|-|-|-|
| 100 | 192 | 34 (192) | 34 (192) | 34 (192) | 34 (192) |
| 200 | 381 | 46 (280) | 66 (381) | 67 (381) | 67 (381) |
| 300 | 574 | 51 (312) | 82 (502) | 99 (574) | 100 (574) |
| 1,000 | 1,934 | 60 (376) | 112 (702) | 157 (984) | 196 (1,229) |
| 10,000 | 19,941 | 64 (423) | 127 (839) | 189 (1,248) | 250 (1,651) |

When a client draws the challenge itself, after the commitment, the probability that it is fooled in one session is at most $`2^{-j}`$, in line with [[Bhatt, Shirazi and Stewart, 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol354-aft2025/LIPIcs.AFT.2025.31/LIPIcs.AFT.2025.31.pdf), Theorem 3]. [Proposition 6](../proofs/adaptive-other-forms.md#4-locks-seeds-and-timelocks) establishes the same under adaptive corruption, adding terms for a forgery, collisions and late preimages. The proposition treats the tree's hash as a random oracle with classical queries, even when the client is the one drawing the challenge.

Bhatt et al. derive $`j`$ from the stake a cheater would forfeit (section 3.3) and enlarge it to cope with parallel sessions (section 4). For a client that draws the challenge itself we use the 64-bit column. If the challenge is a hash, the bit budget must also absorb the attacker's hash queries ([toy](../code/calc/variants/sampled_list_toy.py)). With a pass probability of $`p`$ per challenge, $`Q`$ classical queries succeed with probability roughly $`Qp`$ and [Grover's search](../references.md#bbht98) with probability of order $`Q^2p`$, which doubles the allowance of $`\log_2 Q`$ bits.<sup>sketch</sup> For comparison, compact certificates reveal $`(k + \log_2 Q)/\log_2(\text{signed}/\text{proven})`$ signatures for $`2^{-k}`$ with $`Q`$ queries [[Micali et al., 2021](https://eprint.iacr.org/2020/1568), section IV-A], while ALBA, whose main form needs [a scheme with unique signatures](../ideas/published/published-aggregation.md), reveals 136 for 128 bits when the ratio is 66 to 33 [[Chaidos et al., 2024](https://eprint.iacr.org/2023/1655), Figure 1].

No sample is adequate for votes. With $`f`$ members silent, exactly $`T`$ are left, and the ratio comes to 1.

## Committee changes

### Approved changes

A change lists the next identities, and with them a key for each newcomer and for each member that needs a new one. A block records it only once $`T`$ current keys have signed it under the current domain, so its signatures include $`T - f = f + 1`$ honest approvals. The premise on the next committee rests on what these members checked. Conversely, $`f + 1`$ misled approvals, joined by $`f`$ corrupt ones, install any committee ([play](../code/calc/security/attacks-lists-terms-limits.py)). A change lapses at the next turn and cannot be replayed. An approval is irrevocable: it can be superseded, but only by a recorded change with the same or a higher number. A forced turn discards a change that is not yet ready, and terms must therefore outlast a newcomer's synchronization.

### Members named by a contract

Alternatively, the next members may be a function of the application's state at a fixed height, such as the entries of a contract, which all voters check. Safety then lies with whoever writes the contract's inputs. A guard can pass small changes and hold back larger ones pending approval, but it does not count faulty parties: once stolen, the contract owner's key admits as many new names at each reading as the guard passes.

### Shrinking committees

A committee of $`N'`$ tolerates $`f' = \lfloor (N' - 1)/3 \rfloor`$ faults. When one of $`3f + 1`$ members leaves, the bound becomes $`\lfloor (3f - 1)/3 \rfloor = f - 1`$, so a committee left with 24 members tolerates 7. If the member who leaves is honest, the same $`f`$ faulty members are now over the bound, which obliges approvers to count them against the new $`f'`$ ([play](../code/calc/security/attacks-lists-terms-limits.py)). The cap on carried keys is the old $`f`$, so approvers must also count carried keys and lasting break-ins against $`f'`$ ([limits](../specs/simplex-terms.md#8-limits)). More than $`f'`$ faulty members can halt the chain, and $`N' - 2f'`$ can fork it. A long-term group key faces the same limit.

### Order of joining

If a newcomer counts toward the quorum before it has blocks and state, it is a silent member, and beside $`f`$ other silent members the chain stops ([play](../code/calc/security/attacks-lists-terms-rules.py)). So a change names the newcomer ahead of time; the newcomer follows the chain and uses its new key to sign a readiness message. Either all of the change takes effect or none of it does; a partial change would let old and new faulty members add up. Commonware's resharing puts its roles in the same order: it names the next players an epoch ahead so that they can synchronize, and when a ceremony fails the previous output carries forward ([reshare](https://docs.rs/commonware-glue/2026.10.0/commonware_glue/dkg/reshare/index.html#epoch-artifacts)). One silent newcomer stalls its change until members approve another. Departing members do not go until they hold $`T`$ attestations and have erased, since a member that shuts down earlier never erases.

### Restores

In Simplex, a validator may cast one vote of each kind per view, and never both a nullify and a finalize vote; the engine's journal upholds this rule across restarts ([persistence](https://docs.rs/commonware-consensus/2026.10.0/commonware_consensus/simplex/index.html#persistence)). Restoring a validator's whole folder to an older copy within a term breaks the rule although no party at all is faulty: the restored validator casts a vote in conflict with one that its later self cast. Losing a file or running a second process has the same result. All three events were measured on the engine, run with lists of votes and no counters; on it, one such validator and $`f`$ corrupt ones fork the chain at 4 and 7 members but not at 5.<sup>[measured](../commonware/attacks/tests/votes_restores.rs)</sup> Barring a fault in signing, a standard signature leaks nothing when this happens, unlike a threshold share that reuses a nonce: the member's votes use pairwise distinct nonces. A node of the specification [stops voting](../commonware/epochs/tests/turns.rs) in three cases: when it loses its chain store; when it loses the whole record of its votes, even before the first interval has ended; or when its chain store is set back by two raises or more. It [misses](../code/calc/security/attacks-lists-terms-limits.py) three others: a record that is cut, a younger copy of the chain store, and copies of both stores.

For $`N = 3f + 1`$ and no known bound on delays, no rule that uses only disk, coins, clock and network, and whose final blocks contain only requests that a member received, is at once live with $`f`$ silent members, live after restarts with silent members, and safe after undeclared rollbacks with $`f`$ faulty members. The fork is built from the steps of two honest runs and needs no forgery or collision.<sup>[Lean](../lean/Consensus/Bounds/Main.lean#L14 "Consensus.Bounds.restoreRun, Consensus.Bounds.restore")</sup> A declared restore can be gated: the node draws a nonce, waits for a final block to include it, and votes from the following epoch on. With term-specific keys, a change that lists a new key accomplishes the same.

### Varve

Where [Varve](../ideas/seeds/varve.md) runs with lists, its ML-KEM key and the key that signs its joins should be generated afresh every term, sent in the post, and erased with the vote key. If keys are long-term, an adversary that also holds the keys of $`f`$ faulty members needs to read $`f + 1`$ disks only once to open every later seed of that committee. At $`N`$ = 4 and 7, a passive thief holding $`f + 1`$ disks and the keys of $`f`$ faulty members opens 16 of 16 seeds of a later table. With only $`f`$ disks, or with term-by-term keys, it opens none.<sup>[measured](../commonware/attacks/tests/prepared_seeds.rs)</sup> For an adversary that controls the network, $`f + 1`$ disks suffice with no faulty member, and of each it needs only the key that signs joins ([Proposition 3](../proofs/adaptive-seed.md#4-what-a-read-opens-and-a-mobile-adversary)). If the adversary runs the log, renewal has two further preconditions: timely posts and recovery from outside.<sup>[proof](../proofs/varve-terms.md#8-limits)</sup>

## Alternative designs

The specified design limits key rotation to signed turns, so that clients can skip, and offers no re-entry. Four other designs follow, along with where each falls short.

1. *Keys that change every epoch, with re-entry.* Its ingredients are signatures on each change of committee, spare keys from a one-way chain, an offline recovery key, and a way back for members that have fallen into a false state. The re-entry path breaks, because data of the false branch get signed under the true domain ([play](../code/calc/security/attacks-lists-terms-rules.py)).
2. *The successor fixed an epoch early.* If blocks that were final an epoch earlier determine the next committee, every valid last block names it, and a skipped block that is finalized late still names the true committee. The block on which the successor starts is not fixed by this, however, so misled validators that fall behind must be classed as faulty ([play](../code/calc/security/attacks-lists-terms-rules.py)), and each window becomes an epoch longer.
3. *Keys posted under the identity key.* In every epoch, each member replaces its vote key and signs the replacement with its long-term identity key. A single copy of that key stands in for the member at every turn ([play](../code/calc/security/attacks-lists-terms-rules.py)), so the limit of $`f`$ faulty or read members applies across the entire lifetime of the chain.
4. *Evolving keys in a tree.* As with [Algorand's state proof keys](https://specs.algorand.co/keys/keys-state-proof) for Falcon, each validator registers a Merkle root over many keys, a key to every period. The keys in this variant are produced by a one-way chain of seeds, an idea found in [Krawczyk, 2000](https://doi.org/10.1145/352600.352617). A change of members is then the only thing that changes the committee's digest. The trouble is that every period's key and path, 2.7 kB for $`2^{16}`$ periods, must be delivered to all validators before the first vote or else carried in every vote, raising a vote to 6 kB.<sup>[computed](../code/calc/chain/clients.py)</sup> A thief who steals once gets all later keys ([play](../code/calc/security/attacks-lists-terms-rules.py)), and the design offers no recovery.

## Prior work

| Work | What we take |
|-|-|
| [Snow White](https://eprint.iacr.org/2016/919) | posterior corruption, costless simulation, checkpoints |
| [Kuznetsov and Tonkikh](https://arxiv.org/abs/2005.13499) | forward-secure keys updated at a reconfiguration; the slow reader and a confirming stage (section 4), which section 6.2 also asks of approvals by $`f + 1`$ replicas |
| [Bellare and Miner](https://eprint.iacr.org/1999/016), [Malkin, Micciancio and Miner](https://eprint.iacr.org/2001/034), [Praos](https://eprint.iacr.org/2017/573), [Pixel](https://eprint.iacr.org/2019/514) | forward-secure signatures, and their use on chains |
| [Algorand's state proofs](https://specs.algorand.co/crypto/crypto-state-proofs) | a chain of committees under short-lived stock keys, with samples |
| [Proofs of Proof-of-Stake](https://eprint.iacr.org/2022/1642), [Plumo](https://eprint.iacr.org/2021/1361), [CHAINIAC](https://bford.info/pub/dec/chainiac.pdf) | signed changes of committee with bisection; proofs over such changes; forward links |
| [Winkle](https://eprint.iacr.org/2019/1440), [Tas et al.](https://arxiv.org/abs/2207.08392) | checkpoints by users; limits of erasure |
| [Boneh, Partap and Rotem](https://eprint.iacr.org/2022/1656) | refresh with named signers under a fixed key |
| [Distributed quorum signatures](https://arxiv.org/abs/2607.17700) | approvals from more than $`f`$ as a weak certificate |
