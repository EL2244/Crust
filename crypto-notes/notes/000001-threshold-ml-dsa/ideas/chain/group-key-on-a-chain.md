# A group key beside consensus

A chain whose validators vote with ML-DSA can again give light clients a single public key if it runs a threshold signer beside consensus. The sections here explain how, go through the ways of producing such a key, and weigh how much trust each one needs. Whether a robust signer can put one long-term key on every block at a cost of kilobytes is still unanswered. The page builds on [what a chain takes from BLS](commonware.md) and [lists of votes](vote-lists.md).

## Light clients and a signer beside consensus

If a chain's validators vote with ML-DSA, a block becomes final when a quorum of them has signed it, and the list of those votes is its proof of finality. Outsiders carry this burden. A light client keeps up with headers but runs no node, and every header arrives with a complete list that it has to read. Whenever the committee changes, the client also has to [walk](committees-and-clients.md) from committee to committee, taking the keys of a new committee from signatures by the one before. Threshold BLS lets a client hold one key throughout its lifetime.

We know of no practical threshold ML-DSA signer under one long-term key that produces a certificate within the single message of a vote. Because clients are not on the path that sets the chain's pace, a signer can instead run *beside consensus*. It waits for a block to become final, runs the rounds it needs over its own channels, and delivers to clients one standard signature on the header under a *group key*. A signature is standard if the unmodified FIPS 204 verifier accepts it. The votes do not depend on what the signer outputs. A stalled signer only sends clients back to lists, and the chain does not stop.

The Internet Computer already does this with classical keys. Its blocks are finalized by multisignatures, and state for outside readers is signed by a threshold BLS key that is reshared in every epoch [[DFINITY, 2022](https://eprint.iacr.org/2022/087), sections 5.4 and 8.1]. Beside the same chain, [Groth and Shoup (2022)](https://eprint.iacr.org/2022/506) run an ECDSA signer. The same approach is available for ML-DSA. Moving to ML-DSA alters the signer's cost and the extent to which the key keeps the chain's trust.

## Model and approval rule

There are $`N = 3f + 1`$ validators on the chain, at most $`f`$ of whom may be faulty, and a quorum consists of $`T = N - f`$ validators: 17 of 25 with $`f = 8`$. Every validator votes under a personal ML-DSA key, its *vote key*. The consensus protocol is [Simplex](commonware.md#the-simplex-protocol). In a view, a leader proposes a block, which becomes final after $`T`$ notarize votes and then $`T`$ finalize votes. A failed view is skipped by $`T`$ nullify votes. Epochs group the blocks, and committee changes are permitted only at the last block of an epoch.

Alongside its node, every validator runs one party of the threshold signer. Parties sign only what their application [approves](../ground/definitions.md), and on a chain the approval rule is a single line:

> approve the message (height, digest) if the validator's own node holds that block as final.

The rule involves neither an operator nor a counter, because after a restart a party simply queries its node again. Chains generally use this rule: [Xiang et al. (2025)](https://arxiv.org/abs/2407.12172) (section 3.2) find it in every system they know of.

This rule lets the signer make do with the weakest notion of unforgeability. The forgery game puts the network, the coordinator and the corrupt parties under the adversary's control. The adversary wins only by producing a valid signature on a message that no honest party approved. Signatures on messages that at least one honest party approved are not forgeries. The adversary's advantage in this game is written $`\mathsf{Adv}^{\text{uf}}`$, and a message counts as signed as soon as it is approved.

## Composition with consensus

The theorem below holds across changes of committee. Its vocabulary comes from [the page on committees](committees-and-clients.md).

- A *term* is a run of epochs during which the committee does not change. The term closes with a block, the *turn*, that names the next committee.
- An *attestation* is a signed statement that a header is final. A validator signs one only after seeing the finalization, and $`T`$ attestations from the old committee admit validators to the next term.
- A validator may erase its vote key, after which the key can no longer be stolen. A key that the adversary has not yet read is *unexposed*.

Attesting a false turn takes $`T`$ of the term's keys. As soon as $`f + 1`$ members of the term have erased unexposed keys, $`T - 1`$ keys are all that remain to be stolen, so old terms are safe even against later corruption of their validators.

The lists fail when two honest nodes hold conflicting blocks as final, and $`\varepsilon_{\text{lists}}`$ is the probability of this. While committees keep the bound on faulty keys (condition 3 below), this probability is at most the number of vote keys ever drawn times the probability of forging ML-DSA, plus the probability of a hash collision.

**Theorem.** Let these conditions hold.

1. Validators run Simplex in the configuration of the [model of lists](../../proofs/simplex-lists.md#1-the-model): each leader gets one view, the next leader casts no early vote, and each block is fully tested before the notarize vote. Validators enter each term on $`T`$ attestations.
2. A party does not approve a message unless its node holds the header that the message names as final in a term of this kind.
3. At any approval, each term of this kind in which a node holds the header has at most $`f`$ members whose vote key is faulty. The other terms that validators have entered by then obey the same bound, apart from any term in which $`f + 1`$ members erased unexposed keys while it had at most $`f`$ such members.
4. Over the whole run, the committee that generated the group key, and each committee to which an honest party agrees to move it, has at most $`f`$ corrupt parties.
5. No key of the signer is also a vote key.
6. The group key held by the client is the correct one.

Then

```math
\Pr[\text{a client accepts a header that is not final}] \le \varepsilon_{\text{lists}} + \mathsf{Adv}^{\text{uf}} .
```

By condition 3, the other terms, earlier ones included, must also continue to be safe. For another term of this kind to have more than $`f`$ members with a faulty vote key at a later point, $`f + 1`$ of its members must already have erased unexposed keys while that term still had at most $`f`$ such members.

The argument is brief. Start from a signature that verifies on a header that is not final. Where no honest party approved the header, the signature is a forgery against the signer. Where one did, an honest node held the block as final and the lists have failed. One honest approval is all the argument uses, and it holds for any threshold scheme: the scheme's unforgeability enters only through $`\mathsf{Adv}^{\text{uf}}`$. Clients now inherit the signer's assumptions too, but consensus does not: it still depends only on ML-DSA and the hash function.

## Techniques available on a chain

### Signing only some blocks

Each header includes the digest of its parent, and as a result a signature on one header vouches for all of its ancestors: a client that trusts header 300 can verify header 299 through its digest, then 298, and so on. The key can then sign *due blocks* and no others: the last block of each epoch, where the committee may change, and every $`k`$-th block. The number of signatures drops by a factor of $`k`$. A block that is missed needs no retry, since the next signature reaches back to it. No one can create extra work with requests, because which blocks are due follows from the height. A list is still needed for the newest blocks, those above the last signed one.

Both kinds of due block appear in earlier systems. [BEEFY's mandatory blocks](https://drops.dagstuhl.de/storage/00lipics/lipics-vol354-aft2025/LIPIcs.AFT.2025.31/LIPIcs.AFT.2025.31.pdf) (section 5.1) are the last blocks of epochs. [Algorand's state proofs](https://specs.algorand.co/ledger/ledger-state-proofs) are issued once every 256 rounds. A signature that covers earlier items also appears in earlier systems. [EMSS](https://netsec.ethz.ch/publications/papers/stream.pdf) (section 3), a scheme for signing streams of packets, uses a hash chain through which a later signature covers earlier packets. [CometBFT's light client](https://docs.cometbft.com/v0.38/spec/light-client/verification/) starts from a trusted header and checks older ones by their parent hashes (VerifyHeaderBackwards).

### Sessions started before finality

Finality for a block comes after three network delays: the proposal, the notarize votes and the finalize votes. A signer can spend them on its first rounds. In these *early sessions* the commitment $`\mathbf{w}`$ is opened right away, and finality holds back only the round that releases the response $`\mathbf{z}`$. A session is bound to its proposal and goes unanswered if that block never becomes final: views that are skipped use up nonces. The theorem above holds here too, if a message is counted as signed only when its response is released.

Xiang et al. (section 4) do something similar: they overlap a one-message threshold protocol with consensus. If that protocol's threshold equals the finalizing quorum, the last votes carry its shares, and in a run where no party cheats the output is ready at finality. Suppose that the votes carry no share, that the signer reads from them only who voted for what, neither delays nor bars a vote and signs only final blocks, that timeouts last three network delays or more and that $`f \ge 2`$. Then the delay after finality [cannot always be kept under one network delay](every-block-keys.md#latency-after-finality).

### The chain as coordinator and log

A signer that has to carry on while some parties are silent needs agreement on individual choices: which of the values that parties shared out in advance are counted, whether a batch of nonces is sound, and which nonce goes with which height. That agreement is consensus, and the chain offers it. Each block includes one record of the signer, and finality makes the recorded choices permanent. Blocks of the Internet Computer hold its dealings like this (sections 3.5 and 8.1). In Groth and Shoup's broadcast, each request is matched with a prepared signature (sections 2.5.2 and 2.6.1, Appendix A.5). The height can also pick the coordinator, with no election: any $`f + 1`$ consecutive coordinators include an honest one.

The chain in this role brings [a hazard](every-block-keys.md#forks). A fork of the chain, if one ever occurs, can leave one nonce with a challenge on each branch, and two responses to one nonce reveal the key. Before acting on a choice, parties therefore confirm it with one another.

## Three families of signers

An attempt combines one nonce with one challenge, and at each attempt any threshold ML-DSA signer must decide whether the response may be released. The rejection test that makes this decision can be hidden inside a joint computation, opened so that it is checked in public, or skipped, in which case each signature leaks slightly. The designs for a chain form three families, distinguished by which blocks they sign and how long their key stays in use. Figure 1 draws them as lanes under the chain.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/chain-beside-dark.svg">
  <img src="../../figures/chain-beside.svg" width="640" alt="The chain finalizes blocks by lists. Five lanes below sign each block, one block in k, the last block of each epoch, or a range of blocks under a short-lived key that a long-term key certifies or that validators vouch for.">
</picture>

**Figure 1.** Signers that run next to the chain, which finalizes blocks by lists without ever waiting for them. Designs vary in the blocks they sign and the key they sign under. A short-lived key lasts only as long as its committee.

### A long-term key on every block

Threshold BLS works like this, and of the three families this one is the most expensive. In Moulin, the rejection test is hidden within a multiparty computation (MPC). [Tracked Moulin](../test-hidden/moulin-tracked.md) is Moulin's nonce and test plus a layer that identifies cheaters. The parties prepare jointly secret nonces in batches, and they open one masked value in each attempt. Failed batches can be replayed, later messages are proved on request, and a random sample of each party's pieces for nonces is audited. An honest coordinator thereby identifies a cheater, or finds a party silent, after a few spoiled attempts on average. The argument for this is a sketch. Tracked Moulin has three forms, and each has a weak point.

- In the *tied form*, a fixed set of $`T`$ validators prepares each pool of nonces, and the form stalls whenever one of them lags.
- The *robust form* lets every validator distribute its part of the nonces ahead of time, so that any $`T`$ can sign. Restarts make it stall.
- [*Gyre's engine on every block*](every-block-keys.md#the-form-with-gyres-preprocessing) proves every product, and so no batch fails. It can drop behind the chain, however, if cheaters vote and then stay silent in its signing sessions.

All three spend an MPC nonce on every block. In [Robust Graupel](../test-hidden/graupel-robust.md) the nonces are generated under encryption and not by MPC. [Robust Frazil on a chain](frazil-on-a-chain.md) draws them from seeds, and [the robust variant for large groups](../across/large-robust.md) from pairwise shared keys. Both are only sketched for use on a chain.

### A long-term key on few blocks

The total cost is lower when only due blocks are signed (epoch ends and every $`k`$-th block), but each signature costs more, with no large batch to amortize over. Two of the designs here are built on [Gyre](../test-opened/gyre.md), the design that opens the test. Gyre draws its nonce in a way that lets the tested values be opened, and it corrects false shares.

- *Sparse signing* signs one block in $`k`$. It uses [Gyre on an untrusted log](../test-opened/gyre-async.md), the version of Gyre that settles its choices through a shared log, and the chain acts as that log.
- *Gyre on last blocks* signs just the last block of each epoch, much as the Internet Computer signs one package per epoch under its long-term key ([section 8.2](https://eprint.iacr.org/2022/087)).

These two are the only designs here that do not program the hash. Their security is tied by Gyre's reduction to [the standard signer](../test-opened/gyre-reduction.md) and to the MLWE instance of ML-DSA-65. The engine on a log [adds](../../proofs/gyre-async.md) MLWE with a binary secret (for its commitments to shares), ML-DSA-87 (for identity signatures) and a random oracle (for the engine's internal hash). Gyre on last blocks is an idea without a separate theorem; its assumptions are inherited from Gyre on a log. The same aim is pursued by a third design, [majority Moulin for changing committees](moulin-majority-ahead.md). It hides the test in MPC among an honest majority and prepares cheaper batches beforehand.

### Short-lived keys

[Short-lived keys](../test-skipped/short-lived-keys.md) skip the test. As a result every signature leaks slightly, and a key is used for hundreds or thousands of signatures before it is retired. In exchange, its nonces are simple sums and need no products on shares.

- [Range keys](range-keys.md) cover a range of blocks; a fresh key is dealt together with all of its nonces. With an honest coordinator they still sign when some shares are false or missing. Clients trust a range key because the group key certifies it, or because 9 validators vouch for it with their vote keys.
- *Nilas beside consensus* is even cheaper. [Nilas](../test-skipped/nilas.md) skips the test and retires its key in the same way, and a key is vouched for by the validators that generate it, which sign it themselves. Under such a key each validator coordinates its heights, and nonces stay local.

Vouching with vote keys breaks condition 5 of the theorem, which requires the signer's keys to differ from the vote keys. Both Nilas and vouched-for range keys are affected. For Nilas, Lean proves the chain's part and Nilas's classical bound on vote keys separately, and the claim that joins them is [a sketch](../../specs/side-signer.md#7-what-it-gives).

Because no key in this family is long-lived, a client must either know the committee or hold a long-term key that certifies the short-lived ones. The following section pursues the latter option.

[Freshet](freshet.md) has a different construction. Because it is carried on the votes themselves, it does not run alongside consensus, and the chain's safety comes to depend on its assumptions as well.

## Nilas certified by a root key

Combining rare signatures with short-lived keys gives a signer that covers every block for a client that holds a single key.

Each validator signs its heights under a separate Nilas key, which is generated by a group of just $`f + 1`$ validators. That is sufficient, because a Nilas key tolerates the corruption of all but one of them. At least one of them is honest, and an honest party approves only final blocks, which means one honest signer establishes finality. A long-term *root* key, held by one of the rarely signing designs above, [certifies](../test-skipped/nilas-root.md) all $`N`$ short-lived keys together through a single signature on a Merkle tree of them, and is transferred to each new committee. The client keeps only the root key. Every header arrives signed under a short-lived key, accompanied by the root's certificate for that key. The design and its limits are described in [a separate page](side-signer.md).

## Cost in trust

### Lower threshold

With lists, signing a header of the attacker's choice, against a client that accepts only lists of 17, requires a quorum of 17 of 25 vote keys. Under BLS, provided links are timely, it requires 17 shares. (Helped by honest votes, an attacker with 9 can fork either chain.) For most of the group keys above, 9 of 25 are enough, for reasons that vary with the family.

- *Running parties.* Tracked Moulin's forms, Gyre, majority Moulin and range keys compute on values shared at degree $`f`$, values that any $`f + 1`$ shares can open. Consequently the key can be recovered from the memories of 9 running validators (under range keys, the key of the range).
- *Stored shares.* In majority Moulin, robust Graupel and Frazil, the shares kept on 9 disks are enough to recover the key. Tracked Moulin's forms and Gyre on the chain's log store the key at degree $`T - 1`$ (the tied and robust forms from their first resharing on), meaning an attacker with shares and nothing else needs 17. That figure falls to 9 once a resharing has exposed the shares of absent parties, something late links can bring about, as described below. Each disk also stores the identity key its holder uses to join a batch of nonces, so in any case 9 disks from a committee still in office expose the key.
- *Short-lived keys.* A Nilas key falls to its 9 generators, and any 9 vote keys can vouch for a key that they generated themselves. Freshet's key falls to 9 vote keys, and 8 cheaters who read the disk of one further validator can fork the chain.

Accountability is lost as well. A list names its signers, but a signature under the group key identifies none of them.

### Handover with late newcomers

Some of this reduction cannot be avoided. A late honest newcomer cannot be told apart from a silent cheater, which forces an old committee handing on the key to finish without $`f`$ of the newcomers. Assume that links have no bound on delay, that these newcomers start empty and have received nothing private, that their signatures can be simulated without their keys in a way the verifier does not notice, and that any $`N - f`$ newcomers can sign. Under these hypotheses, $`N - 2f`$ newcomers can [impersonate the late ones and forge](../walls/handover.md), and $`N - 2f`$ is once more 9 of 25. The simulation is proved for hedged ML-DSA under [conditions](../walls/handover.md#premise-5-and-hedged-ml-dsa-signatures). Our vote and identity keys sign deterministically, and a handover that uses their signatures lies outside the proof.

Commonware [records the matching limit](../../specs/commonware-interface.md#5-limits-that-the-crates-state) for its own resharing. There, late links can reveal the shares of $`f`$ honest parties and leave $`f`$ cheaters one share away from the key. The same documentation points to the classical fix, encrypting shares and attaching zero-knowledge proofs, and the release includes an implementation of one such protocol, [Golden](https://eprint.iacr.org/2025/1924). In one post-quantum instance of this fix, [sealed shares](../test-hidden/obstacles.md#matching-both-thresholds-of-bls) (a sketch), a lone cheater can abort the run. A second instance runs the encryption in the opposite direction: [each newcomer publishes encrypted pads](enrolled-pads.md) in advance on a public board, a chain for example. In that design a late newcomer need not do anything at the moment shares are sent to it, and the stored key loses none of its threshold. The linked page proves the resharing on paper; its signers and the rules of the board are sketches.

### Conditions for progress

Committees change with height, independently of how far the signer has got. On links where votes may overtake the signer's messages, an attacker able to tell those messages apart from votes can hold them back while the votes go through, and in this way stop any signature from being produced. [This holds](../../proofs/group-key.md#3-heights-are-deadlines) if every member leaves and stops at some height, or if the messages must be sent and read within one committee's term, as they must once an epoch's working state is erased at a fixed height. Progress calls for two more rules. First, leavers hold on to their shares until public evidence attests that a later committee holds the key. A signature under the group key on the public record of the new sharing is one example. Second, as 8 consecutive coordinators may cheat, no epoch is allowed to last fewer than 9 runs of the signer, and epochs must run longer where each honest coordinator learns independently who cheats.

### Past committees and key recovery

The main theorems for the long-term keys fix the corrupt parties in advance ([adaptive forms](../../security/adaptive.md) are treated apart), and every committee that has ever held the key counts against the bound. The designs on Gyre's engine keep each share encrypted in a public output, and an old disk opens it until the disk is destroyed. In the tied and robust forms a decryption key must be drawn for one dealer and epoch: a long-lived one would open a resharing that the attacker recorded. An old identity key, on the other hand, still lets its holder join a batch or receive shares as a newcomer until its disk is destroyed. The fix, taken up in the page on [old shares](../across/old-shares.md), is for each committee to draw all of its keys from scratch. [The move of Frazil's key](../test-hidden/seed-key-moves.md) follows this fix, and goes on counting a committee until that committee erases.

Nothing can be done after the fact. A recovered key signs any header until all clients have replaced it. The one thing that limits such a loss is a key with a [fixed end](../across/patterns.md), that is, one due to retire at a predetermined point. Short-lived keys have such an end; the root key certifying them does not.

### Differences from a BLS key

The non-uniqueness of ML-DSA signatures keeps the group key from providing the random seed of a view or encryption to a future view. For the seed, committees of up to 25 have an exception: a [stateless signer](../test-opened/stateless.md) that outputs one signature per message. [Stateless Frazil on seeds](../test-hidden/frazil-stateless.md#cost-and-comparison) does so for a committee of 25. It presupposes dealt keys, its uniqueness holds assuming ML-DSA-65's lattice problems are hard, and its progress is argued in a sketch.

## Savings for readers and the open problem

Validators save nothing, because the votes are already in their hands. A client that follows every block reads one signature in place of the list that comes with each block (56 kB at 25 validators), [a saving of 53 kB](../../benchmarks/group-key-on-a-chain.md#savings-for-followers). That saving is set against the bytes that the signer adds at each validator.

The biggest gain goes to a client coming back after a long absence, and that gain needs a long-term key. If the client holds the root key of the previous section, it reads the newest header, the short-lived key that signed it and the certificate from the root for that key, skipping everything in between. Suppose the long-term key signs only the last block of each epoch. Then one signature vouches for the committee that the signed block names, and no walk is needed. The client reads that committee and one list for the newest header. A server can present an older last block, and in that case the list deserves no more trust than the keys of the past committee named in that block.

Besides lists and a group key, a third option is a [proof about the list](../aggregate/aggregate.md). No shared secret is involved. Its security also rests on the proof system. One layer treats the proof's hash as a random oracle, with a heuristic added for the quantum bound, and two layers add a premise with no known reduction to a studied problem. Against classical attackers it reaches the level of AES-128, lower than that of a list. It beats a list on size only in larger committees.

One case has no answer yet. It is a robust signer that puts one long-term key on every block for kilobytes, with eight cheaters in 25 and no outside helper. Five designs get closer than the rest, but each falls short on one requirement.

- [Robust Frazil on a chain](frazil-on-a-chain.md) takes its security from the standards only, and its key can follow every new committee. Its forms, however, are only sketched, and the waiting time has no proved bound.
- [Graupel with disputes](../test-hidden/graupel-cheaters.md) is the closest in bytes. Its premise is a problem at rung 4b, with no known reduction to a studied one. But some lies end by blaming a pair of parties or nobody, and one cheater can prevent a move of its key without being named.
- [Robust Graupel](../test-hidden/graupel-robust.md) achieves robustness, but the traffic from each party for one signature runs much higher than kilobytes.
- [Packed Moulin](../test-hidden/moulin-packed.md), a variant of majority Moulin, has each party send a similar amount, counted before the coordinator's share is added. It lacks robustness.
- [Robust Pingo](../test-hidden/pingo-robust.md#comparison-with-other-designs) is for a committee that does not change. Its security needs MLWE at other distributions or sizes, and it takes links to be timely. Its key [can follow only a few committees](../test-hidden/pingo-key-moves.md).

## Credit

A signer beside consensus borrows its structure from the Internet Computer (DFINITY, 2022) and from Groth and Shoup (2022). The rule that only final blocks are approved is described by Xiang et al. (2025), who also overlap a threshold protocol with consensus. Signing only some blocks is an idea from BEEFY and Algorand. Letting one signed header cover its ancestors comes from EMSS and CometBFT.

See also [the every-block designs](every-block-keys.md), [Nilas beside consensus](side-signer.md), [Tracked Moulin](../test-hidden/moulin-tracked.md) and [the composition theorem](../../proofs/simplex-lists.md#3-the-theorem) (Theorem 7).
