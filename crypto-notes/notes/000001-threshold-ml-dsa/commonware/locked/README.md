# chain-locked

The crate runs Freshet on the Commonware crates as they are published, with none of them patched. Commonware's consensus protocol is Simplex, and each of its finalizations is a single standard ML-DSA-65 signature, which a verifier following FIPS 204 to the letter accepts. The design is explained in [the page](../../ideas/chain/freshet.md), and the code carries out [the rules on a chain of terms](../../specs/freshet-bytes.md#7-on-a-chain-of-terms).

## Overview

A notarize vote opens a salt, and a finalize vote opens the response. Both values are computed the way [freshet](../../code/freshet) computes them. These openings are possible only when a view has material prepared before it begins. Supplying that material is the job of a *session*, which the members prepare during each epoch for the epoch that follows. A session is made up of the keys and, per view, a nonce with its locks. Preparation happens in *tries*, and each try has a different coordinator. The outcome goes into a block as a *card*, containing the keys and the members' vouches. *Covered* views are those that fall within the terms of the card. Benchmarks list the costs [for each component](../../benchmarks/designs/freshet.md) and [by number of validators](../../benchmarks/commonware.md#freshet).

## Running

Run `cargo test -p chain-locked`, `cargo run -p chain-locked --example demo` and `cargo bench -p chain-locked` in the commonware/ directory. For link authentication, the tests and the demo use Ed25519 identities. In [chain-sim](../sim), the configurations `freshet` and `freshet-liars` carry the votes over a network stack and get their sessions from the ideal dealer.

## Assumptions

### Cryptography

The crate's results assume what the core and [chain-epochs](../epochs) assume. These are MLWE and SelfTargetMSIS in the random oracle model, unforgeable ML-DSA-65 and ML-DSA-87, ML-KEM-1024, authenticated links, and an adversary that corrupts up to f members of a term in total, choosing them adaptively during the run. [The proof](../../proofs/freshet-adaptive.md#1-the-game-and-the-theorem) is not machine-checked. Its argument presumes that preparation erases its state in the way specified, and that no later state of a seed's source lets the seed be recovered. A member whose state is reset or cloned counts among the f from that time, and one whose seed serves twice from before its first use.

### Consensus engine

The scheme does more with the certificate traits than their documented contract covers. For a covered view, its batch check reports no notarize or finalize vote as verified, and its certificates reach the engine in the form of messages. The application fully verifies each block before the notarize vote on it, and allots a session at least 4N views. Each leader leads one view, as chain-epochs fixes. The [theorems on lists](../../proofs/simplex-lists.md#6-what-lean-covers) for stable leaders, early votes, the handoff and the deferred wrapper are not carried to Freshet.

### Configuration

Views, spares, deployment and patience are identical across members, and no adversary chose the deployment. The chain sets `Params::addressed`. This setting makes equal vote keys impossible, in exchange for one additional signature on each post and [a search on addresses](../../specs/proved-lists.md#6-limits). Nodes refuse to start unless it is set. The `filler` setting is no smaller than the node's `payload`, and the `patience` of `service::Config`, which times the count for retirement, is at least twice the leader's timeout. The patience named under timing is that of `prepare::Config`, which times tries. The `mocks` feature is left disabled. The crate switches on freshet's `parts` feature and checks signatures itself. In doing so it becomes responsible for the obligations of `Claim::accept` and `Carded::read`. `lasting` is a node secret, and the channel accommodates messages of `prepare::MAX_MESSAGE` bytes.

### Timing

The wait exceeds a member's longest step and the spread of the times at which honest members enter an epoch. The patience exceeds the duration of a try under attack plus one and a half times this spread. An epoch lasts longer than f + 1 patience periods at the fastest block rate plus f + 3 further heights, with an extra f for every time that cheaters who force a retirement lead again before the card is recorded.

### Storage

The session store sits next to the vote key, is kept out of backups, and has a partition to itself. The actor started by `prepare::start` runs until the node's handle ends, including on a dead chain store, because this actor erases the sessions at a halt. The board of records belongs to the chain's store and is kept or lost with it, and that store is kept or lost whole. A node starting on an empty chain store does not adopt a board left behind.

Write access to a store of secrets counts as corruption of its party. A forged store can be loaded, after which it produces a second salt. Blind writes combined with loads reveal the contents, also under a tag. In [experiments](../../code/experiments/attacks-varve-freshet/tests/stores_disk.rs) on the core without a tag, [a forged store](../../code/experiments/attacks-varve-freshet/outcomes/freshet-writer.txt) results in a second salt. [Blind writes](../../code/experiments/attacks-varve-freshet/outcomes/freshet-blind-writes.txt) recover an entire share in roughly 128 loads per byte, but recover nothing if the node stops at a refused load. This crate does not stop but erases the session, so blind writes meet one refused load for each session, unless the writer can stop the node or hold back its writes before the erasure reaches the disk. Hence no other party may write the store. The engine's journal and the board are subject to the same requirement. Rolling back the journal leads to a second vote, and through it to the key. The loss of a part of the journal is not detected. In [experiments](../../code/experiments/attacks-varve-freshet/tests/stores_records.rs) on the core alongside f corrupt members, a single restart with the record lost produces [two finalizations and a forgery](../../code/experiments/attacks-varve-freshet/outcomes/freshet-second-vote.txt) at N = 4, 7, 10, 13, 16 and 25, and none with the record kept. At N = 5 and 6, N - 3f restarts are needed.

### Channels

Channels are stacked in the order network, relay, `Trim` and `Deliver`, multiplexer. Because no signature covers a share of a finalize vote or the body of a row, their origin depends on the engine's check that the sender of a vote is its signer. Every channel below the engine must preserve the authenticated sender of a vote, and no other path may hand votes to the scheme.

## Structure of the code

Every rule is implemented as plain functions, and the stateful parts of the crate call these.

| Rule | Plain functions | Called from |
|-|-|-|
| votes 1 and 2 | `session`, `judge` | `Scheme::sign`, `Locks::row`, `Locks::share` |
| votes 3 and 4 | `judge` | `Scheme::verify_attestations`, `Scheme::verify_certificate` |
| held votes and their certificates | `held`, `notes` | `Locks`, `Deliver` |
| records, locked blocks | `record` | `Service` |
| retirement | `notes`, `record`, `prepare::rules` | `Locks::votes_in`, `Service::scheme`, `prepare` |
| sessions on a channel and on disk | `prepare::wire`, `prepare::rules` | `prepare` |
| votes and certificates, short votes, the relay's layout | `forms`, `cut` | `Trim`, `Cut` |
| the client | `client` | |

One rule departs from [the steps](../../specs/freshet.md). The count for retirement reads the node's own votes in covered views a fixed time (`patience`) after each vote, which delays a retirement by that amount.

The tests in [tests/twin](tests/twin) check the plain functions other than `client`, the count for retirement and the erasure of later names against second implementations of their rules. Those second implementations are not independent.

## Verification

| Item | Evidence |
|-|-|
| The plain functions in the table above | [Lean](../../lean/ties/Refine/ChainLocked/Main.lean): on 64-bit words, each function returns from states that satisfy its invariants, on all incoming bytes under 2^60 and on other arguments in the ranges that its claim names, and produces the reply, state and output of [the rules in Lean](../../lean/ties/Refine/ChainLocked/Statement.lean), building on the refinement proofs of freshet and chain-core. Code outside these proofs chooses the epoch above which files are erased, so no claim states which files a node keeps when it enters an epoch or takes a turn. No claim covers the erasure rule that this code builds at a halt |
| What these rules guarantee | Lean: which blocks are locked; one card and one retirement per epoch; the board after a stop; one value each for rows and shares in a view on one loaded holding, for messages that name the view and unless a digest or μ is 64 zero bytes or 64 bytes of 255 (the engine alone excludes two plain votes, a finalize vote alongside a nullify vote, and a second vote after a restart); every formed or known certificate passes rule 4, if calls bring only votes and certificates that passed their tests; notarizations and cards pass the checks of freshet; and the space and rate of pieces. No claim states that certificates form, and no bound of freshet is carried over to the chain |
| One view on the translation | a test: [a run](../../lean/ties/test/locked-run.sh) of the translation gives the crate's card, notarization and finalization |
| Vote keys, checks of lists, the relay's cut, `Live` | not proved: laws that the Rust of the backend `Plain` is assumed to satisfy, tested in [tests/laws](tests/laws/mod.rs) and [tests/twin](tests/twin) |
| Tasks, locks, disk, clock, codecs, the engine's traits | no refinement proof: `scheme`, `service`, `locks`, `channels`, `desk`, `prepare` and `prepare::run` call the plain functions. The proofs treat a call on the held votes as one step, and show nothing about faults, wiping or time |

These proofs assume that the crate's hashes, drawn from cSHAKE256, never run out of values, and that calls of ML-KEM return. The code bounds neither sampling loop. ML-KEM's loop is not translated but is instead taken as a law that returns. Both premises cover all inputs, so the claims are empty if a loop runs on for any one ([hashes](../../lean/BOUNDS.md#s18), [streams](../../lean/BOUNDS.md#s55), [ML-KEM](../../lean/BOUNDS.md#s43)). Apart from this, the model that samples a signature's challenge reads no more than 256 bytes of hash output, matching the code ([bound](../../lean/BOUNDS.md#s4)).

Changes to the plain functions that break the proofs are listed in the file mutants.tsv, along with harmless changes that leave the proofs intact; [tests/mutants.tsv](tests/mutants.tsv) lists the changes that the tests reject. Fault injection is restricted to the crate's unit tests ([tests/faults](tests/faults)), so that the other tests, the demo, the benchmarks and chain-sim run the translated files unaltered. The translation of the Rust that the proofs work from is kept in [lean/ties/Rust/ChainLocked](../../lean/ties/Rust/ChainLocked).

## Limitations

### Keys

Parties holding N - 2f vote keys (f + 1 for N = 3f + 1) learn the keys of an epoch, with or without states ([measured](../../code/experiments/attacks-varve-freshet/tests/freshet_vote_keys.rs) on the core, one key at a time). The same keys go to f cheaters who read an honest member's memory once while a preparation is under way. For N = 4, 7 and 13, a read made after any of rounds 1 to 7 is enough to forge and to recover all nonces. The seeds and the points of degree f are erased after round 8, and from then on a read is the same as reading a disk ([experiment](../../code/experiments/attacks-varve-freshet/tests/reads_memory.rs), [outcomes](../../code/experiments/attacks-varve-freshet/outcomes/freshet-read-in-rounds.txt)).

In groups of up to 12 members, f + 2 disks recover the key without a view, f + 1 disks leave less than the full margin, and from 9 members some sets of f + 1 disks are estimated to give a key that has served its views. From 13 members upward, f + 2 disks fall short of the key if everyone who made it was honest (rounding gets between 26 and 120 of 256 places right for N = 13 to 37). In that range the key falls to f + 3 disks, and to f + 2 when f of them belong to cheaters who made the key along with one honest dealer, or after public signatures have appeared (512 for N = 13, 960 for N = 25). The thief in these experiments decides which disks to read ([experiment](../../code/experiments/attacks-varve-freshet/tests/reads_disks.rs), [with signatures](../../code/experiments/attacks-varve-freshet/tests/reads_signatures.rs); outcomes [by disks](../../code/experiments/attacks-varve-freshet/outcomes/freshet-read-holdings.txt), [by makers](../../code/experiments/attacks-varve-freshet/outcomes/freshet-read-holdings-makers.txt), [signatures at 13](../../code/experiments/attacks-varve-freshet/outcomes/freshet-signatures-13.txt), [at 25](../../code/experiments/attacks-varve-freshet/outcomes/freshet-signatures-25.txt)).

After reading an honest member's sessions once, f cheaters can fork the chain while holding no vote key: one to three honest finalize votes are signed, and a rival block reaches finality ([experiment](../../code/experiments/attacks-varve-freshet/tests/reads_disks.rs) on the core, [outcome](../../code/experiments/attacks-varve-freshet/outcomes/freshet-one-read.txt)).

The vote keys of f + 1 members vouch for any key to a client, where forging a list needs T of them. On the core, for N = 4, 5, 10 and 25, f + 1 keys make a card for a key belonging to the thief, f keys fail to, and a reader that insists on T vouches refuses the card ([experiment](../../code/experiments/attacks-varve-freshet/tests/stores_lists.rs), [outcome](../../code/experiments/attacks-varve-freshet/outcomes/freshet-vouch-keys.txt)).

### Progress

Late entries, restarts and losses can leave an epoch on lists: invitations and pieces are sent once, and a restart abandons the try in progress, begins the wait for later tries again, and forgets the card and the order of kept sessions. After a restart a member can join the same try again, so if its source repeats seeds across the restart, the member counts among the f ([proof](../../proofs/freshet-resets.md#2-the-theorem)). At N = 4 and 7, with a patience of 10 s, no try delivers a card once f + 1 members are 9.5 s late, once one member is 6.3 s late while f members are silent, or once one member is 0.8 s late while f cheaters answer the invitation and nothing else. This last delay is about two waits, whatever the patience. If f silent members lead the other tries, one restart within a try has that effect at any delay. A lost request leaves 6 holders of 7. The general bounds appear in Section 6 of [the byte specification](../../specs/freshet-bytes.md), and [tests](../attacks/tests/freshet_tries.rs) replay these cases ([outcomes](../attacks/outcomes/freshet.txt)).

A session can be retired by cheaters if an honest member lacks it, restarts while the cheaters are silent, or is far enough away that a later view becomes final first ([experiment](../attacks/tests/freshet_chain.rs), [outcomes](../attacks/outcomes/freshet.txt)). Corrupt coordinators can hold back a card until members have dropped its session.

### Views that use lists of votes

Lists of votes are used in the first epoch of a term, in the last block of each epoch and in views beyond the table. They are also used for terms with more than 128 members, and for terms whose size leaves fewer than 4N configured views or makes those views need more than 16 keys.

### Secrets in memory

The one-time seal of a dealing is computed once. The dealer tests it as its receivers do before it leaves, and a failure withholds it and counts as a fault in signing. The core of freshet also computes the row and the check of a notarize vote once. There, at N = 3f + 1, f cheaters together with one fault in the value under check can lead to a second salt, and through that salt to the key ([test](../../code/freshet/tests/hiding.rs)). This crate computes rows and shares twice, each time from the loaded holding and the decoded table, and a difference withholds the vote and counts as a fault in signing. A machine fault that corrupts a value before those computations, during the preparation or during decoding, is not detected. At N = 3f + 1, such a fault combined with f cheaters can bring about a second salt. A flip in the holding or table in memory while the epoch runs is not detected either, because both computations read that same memory and no check of it follows the load. A flip in w1 or in one of the table's keys alters the challenge and can expose the member's share. No test injects such a flip into this crate.

Shares, rows and a member's replies in the preparation that never leave the member are wiped on a best-effort basis ([tests](tests/faults/memory.rs)). A panic while a row or share is formed sets the mark of a fault in signing, which ends all signing in the process ([tests](tests/faults/mod.rs)). When a member is left out of a try, its points, lock rows, columns and shares stay in memory at most one patience period plus one step past the moment it started in that try. A member that takes more than one patience period leaves that try without a vouched session. The patience ends the member's part and nothing else. The coordinator's part has no such limit and carries on, and a check, echo or signature that is under way still leaves. A session already handed over for keeping is written to disk anyway, with no vouch. Once begun, a preparation step runs until it completes, and its secrets are left unwiped until then. After a halt or the start of a new try, nothing of such a step is sent or stored. A halt is held until the member's step has finished. At a halt, a final turn or the end of its epoch the loaded holding is dropped once a row or share that is being formed is done, and that vote may still be signed.

### Sessions on disk

At start, a stored session that fails to load is erased, and a faulty read, build or committee size loses it this way ([experiment](../attacks/tests/freshet_tries.rs)). A faulty build or a wrong size takes every stored session of the node, and at many nodes the epoch loses its locks. A whole file of another member, or of another chain with as many members, is not refused at a start. It results in no locked vote, a node left with no holding of its own calls to retire, and the file is erased by the epoch in its name. A file that names an epoch after the next one goes at a turn or when the node next enters an epoch, also if no other copy of it is left. Stored sessions should be erased before parameters change: they carry no revision number. A stopped node leaves its sessions on disk until the next time it enters an epoch or starts on a dead chain store.

### Load

Cheaters who go unidentified make a try longer by the transmission of about 6f² parcels and by two waits in each round. When no showing is drawn, a try at N = 7 grows from 4.2 s to 15.2 s, and one at N = 10 from 6.4 s to 25.2 s ([experiment](../attacks/tests/freshet_tries.rs), [outcomes](../attacks/outcomes/freshet.txt)). Showings of spares reach f(N + T), a count the patience must cover: false sums draw fT showings on honest dealers, and false spares, which identify their dealers, draw another fN ([proof](../../proofs/freshet-spares.md#5-costs-and-limits), [code](src/prepare/run.rs)). Cheaters can load the coordinator's memory with up to 4f² parcels or 2fN showings. These counts are in Section 6 of [the byte specification](../../specs/freshet-bytes.md). While the clock stands back, the notes on ended views grow with each view of the session. The engine's journal keeps each vote at its padded size. Votes with rows get no evidence format here.
