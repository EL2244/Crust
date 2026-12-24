# yedoma

The crate `yedoma` provides an implementation of Yedoma according to [specs/yedoma.md](../../specs/yedoma.md), layered on [the seed-based engine](../seed-engine/README.md).

## Overview

In Yedoma, 2f + 1 or more parties evaluate the rejection tests of the ML-DSA-65 signer itself in MPC. That is why keys are distributed as in the standard. For a typical matrix, signatures from honest runs lie at most 2^-70 from the standard distribution if the standard signer passes at its usual rate under the key and the hash. The distance is at most 2^-67 for nearly all keys and a random hash.

The protocol runs in two phases.

- **Preprocessing.** While the message is still unknown, the *preparers* run batches on the engine. A batch draws nonces, rounds their commitments, and sorts the few places near a test's boundary into *slots*.
- **Signing.** With the message in hand, T *online* parties evaluate the tests on these slots in a *run*, check whatever they have opened, and release the response.

The kept part K of a nonce can be reused unless some run has read it. A *gate*, the mask of the low part, can be reused on the same condition. A run's request designates n_S of the online parties as *approvers*, and the other online parties are *helpers*.

A *sealed* form, switched on by the feature `sealed`, tolerates some cloned parties and repeated random bytes, because in that form each batch advances in step with its *guards* ([section 10](../../specs/yedoma.md#10-the-sealed-form), [its proof](../../proofs/resets-seeds.md#2-yedoma)).

See [the idea page](../../ideas/test-hidden/yedoma.md) for the design, [the proof](../../proofs/yedoma.md) for the theorem ([on slots](../../proofs/exact-on-slots.md)), and [specs/yedoma.md](../../specs/yedoma.md) for the steps and message formats. [Section 9](../../specs/yedoma.md#9-beside-the-proof) of the specification records where the code departs from the proof.

## Assumptions

Up to f holders are corrupt, all of them from the outset, and the coordinator may deviate from the protocol. For any hash function and without a lattice term, unforgeability reduces to that of the standard signer with t published. The reduction also needs a typical matrix A (three averages over matrices). The number of key generations enters the bound as a factor, as does a second factor that is under 1.07 for up to 2^66 prepared attempts, used or not, and under 1.52 for up to 2^69.

The protocol's PRF is KMACXOF256, its classical random oracle is cSHAKE256, and it uses ML-KEM-1024 for pairwise keys and, where the set-up opts for it, AES-256 for long streams. The theorem is stated for KMAC. AES-256 brings in a term for each key of a hidden stream and, where blocks repeat, [a factor near 1](../../proofs/seed-engine-adaptive.md#7-streams-from-aes-slots-and-erasure) that grows with the batches joined and the square of their size.

The duties below fall to the caller.

**Signing and failures.** The caller

- builds each Approval itself from a message that it approves and from the group of the share whose own report names the key, profile, holders and origins that it approves for (a group received from another party can belong to another list), hands it to each call of Party::sign in which it is an approver, and calls Party::withdraw upon withdrawing the approval or upon a run's timeout;
- delivers the Close that Turn::Empty carries; gives Coordinator::request only salts answering the latest Coordinator::ask (names listed since an earlier ask would be left held by the parties); calls Party::abandon and Coordinator::fail when a batch times out or a preparer fails a check, learning of this from all preparers before the next call to the coordinator; calls Coordinator::abandon on a failed run; and calls Party::discard and Coordinator::discard if they disagree about what is held.

**Randomness and counts.** The caller

- feeds fresh uniform bytes to salts, to key generation (outside the sealed form) and to import, using none of them for more than one call (under plain keys, the only bytes Party::salt rejects are those of its previous salt), and erases them after use; as an owner it puts its stored count of splits in eight of the 64 bytes for import::split, which no call checks (section 8 of the specification);
- bounds the attempts it joins under one key, and the batches it joins and the runs it starts summed over all its keys, so that total attempts under a key are below about 2^66 and total batches below 2^62, given that the coordinator starts batches without approval. No holder sees all batches, which is why each stops at these totals times (M - f)/(N - f) ([Lemma S8](../../proofs/yedoma-as-specified.md#5-the-theorem)). Once several splits of an imported key have had a trial, the factor for attempts is (M - f)/N, and the bounds of all lists of holders add. Party::joined counts batches and attempts from the moment a Party is created, and the caller persists the totals before it sends the Join message.

**Storage.** The caller

- never clones or restores a Party or a Keygen, as a clone that continues twice reveals the key (in the sealed form, after the budget described under Limitations is used up); it is free to keep a Share and Keys and build a new Party, which holds no items;
- stores Share, with its group, and Keys only under authentication with a separately kept key; guards Keys and its ML-KEM seed as closely as a Share; erases Keys only when it also erases the last Share that admitted them; and regards them as shares of each key that has ever run on them (moving a shared set-up has no specified procedure);
- is the only writer to the store, since a forged store can be loaded, and blind writes mixed with loads can read the store, even under a tag.

**Set-up and key generation.** The caller

- gives import::take a list with the kid of each stored key, of each erased key whose Keys are still kept and, toward one owner, each kid that this owner's erase message has named, and calls import::take, Keygen::new and Keygen::sealed only on a set-up that it chose itself (Party::new accepts no other Keys);
- supplies its dealer's public key from its own records (none for a run), and names a dealer only where the key trusts it, as a dealer can replay every batch;
- receives the string over a private link that authenticates each byte, as the string's digest is unkeyed, takes it only on the link of the owner that it knows for this public key, gives import::take the key that authenticated this link and the public key from its own knowledge, never from the string, and keeps to one profile and one version for all keys of these holders, and runs no other design on their set-ups ([duty (D3)](../../proofs/yedoma-as-specified.md#1-setting); keys of two designs on one set-up take the duties of [a further proof](../../proofs/second-committees-seeds.md));
- when streams are whitened, checks the form in fresh reports on the set-up from all holders, keeps the caps of [section 13 of the engine](../../specs/seed-engine.md#13-whitened-streams), and takes AES-256 to be an ideal cipher;
- draws the profile, the holders and their authentic ML-KEM keys from its own knowledge, and hands these keys to Keygen::new, Keygen::sealed and import::take, which reject keys of other holders or of `Setup::firm` by their digest alone;
- restricts the ML-KEM keys to set-ups, caps the number of key-generation runs that it joins, summed over all its keys, processes and restarts and raised before its Join message leaves, abandons a key generation that times out, and files approvals by kid;
- takes the public key from its own share, and uses the key only after all holders have reported one kid, tr, profile, digest of the holders and both origins over authenticated links; it checks these against its own record, and confirms that each of the N reports names this group's kid and tr.

**Import.** The caller

- as an owner, waits until all holders have reported the set-up with its origin, which it checks against its own record, and then passes import::split the holders' ML-KEM keys from its own record and the parameters from these reports, never from its own profile, having checked that the parameters are equal in all N reports and name its version of the engine (no call checks this);
- erases a share on its owner's message only for the kid named in that message, refuses strings for a public key for which it stores a share, and replies to Used with a report only if import::holds passes on the stored share under this kid, its keys and the string;
- sends Share::report only after storing the share, keeps one record for each public key, files shares, approvals and counts by kid (its bounds are totals over all splits of a key), and never erases or overwrites a stored share of its own accord;
- under an imported kid, joins no batch or run and approves nothing until it has stored a trial from the owner's link;
- observes the import duties at the end of section 8 of the specification and in [Tables 5a and 5b](../../proofs/second-committees-seeds.md#5-yedoma). As owner it marks each link durably before its string leaves, and sends once on each link; checks with import::matched the digest attached to each report, which the holder computes by calling import::handed on its stored share and sends over the private link to the owner and to no one else; keeps, for a split, one digest covering everything it stores and checks that digest on each read; counts a failure of either check as a refusal, which takes a new split; erases the key only after all N holders have reported under the kid of its latest split and each has passed its trial; stores its secret key once, in the form that results from import::keep (import::keep only appends the digest, so the caller first checks the result with import::test_copy against a tr read separately from the key, leaves everything unchanged if the check fails, and otherwise replaces all copies without a digest, backups included; after an interruption, a copy that passes takes the place of the others, and loads and restarts never call keep); uses import::test_copy, before a refusal marks a kid as dead and again before each erase message, to check this copy, as read from its store in that step, against the tr in its record, and on a failure marks nothing and sends nothing; records a kid as dead before that kid's erase message goes out; never erases the key in response to reports under a dead kid; and writes its record and copies whole, lists each copy in the record, erases the key's other locations before the first split instead of replacing them, and carries out the last erasure in the three steps of section 8;
- as a holder, builds its message on a release from the values that Party::sign_and_tell returned under this kid, as held in memory, never from a signature or from a message of another party (no such values come back from Party::sign).

**The sealed form.** Under a sealed profile (feature `sealed`), the caller

- carries out the engine's duties for this form, creates one Process at each start, and reads all Keys through that Process;
- lets bytes repeat only inside one process. Any restart on repeated bytes, no matter when it happens, counts as a clone for all names in the store, so the 64 bytes are the place for a clock, or for a counter that no restore rolls back;
- never stores a share under a kid that the process holds or has held;
- keeps one counter of batches, one of attempts and one of key-generation runs, shared by all of the holder's processes; no restore rolls these back, and they advance after the joining call and before its message is sent, not at the salt (in key generation, the first Keygen::step is this call);
- names the sets of guards, taking them from its own record (Party::admit_guards).

## Running

    cargo run --release -p yedoma --example demo
    cargo run --release -p yedoma --features lab --example seals
    cargo run --release -p yedoma --features lab --example streams
    cargo test -p yedoma
    cargo test -p yedoma --features lab
    cargo bench -p yedoma --bench rows -- quick
    cargo bench -p yedoma --bench rows -- quick guards=yes
    CT_EXAMPLE=sealed bash ct.sh yedoma

The crate's features:

- **instruction** (on by default) uses the processor's carry-less multiplication instruction.
- **sealed** (on by default) provides the sealed form. check.sh tests the crate both with and without it.
- **lab** adds machinery for the tests: rules that can be disabled, hooks for cheating parties, and a trusted party in place of batches.
- **whitened** switches on the engine's feature of that name. Under that feature, plain set-ups on [whitened streams](../../specs/seed-engine.md#13-whitened-streams) are admitted and sealed ones are not, even when a different crate in the build is the one that switches it on.

The example seals tallies what the sealed form adds to a later signature on slots, and the example streams tallies the residues that one seed's long streams give under one name. Their reports sit in [runs/](runs), as do runs of the benchmark on streams from Keccak. In those, the first batch among 17, 19 and 22 holders took ten to eleven times as long as on AES, and an attempt in the steady state eight to fourteen times.

The feature lab is off for the demo, the benchmark and ct.sh. It is also off for the vectors and the campaigns on real batches under the first test command.

Most cells of the benchmark have f + 1 approving parties and all N online. The benchmark measures the steady state, and separate rows show:

- the batch that fills the pool (two batches with parts prepared in advance);
- a first signature from batches of eight attempts, rounded up to whole slots;
- the pool, counted as though packed, with bit planes in whole words (store-pool);
- an individual attempt, which varies in size much less than a signature does.

## Code map

| Step of the specification | Code |
|-|-|
| Profiles, codes, turns (section 1) | profile |
| Keys, key generation, import (sections 2 and 8) | key, keygen::{Keygen, Host}, import |
| Circuits on lines (section 3) | gates, lines |
| Sorting and tables (section 4) | sort |
| A batch (section 5) | deal, layout, batch::{Batch, Watch} |
| Signing (section 6) | Party::{sign, sign_and_tell}, sign::Script, give, count, Coordinator::{choose, begin, round, resume} |
| The sealed form (section 10), under the feature sealed | sealed, Profile::under, Keygen::sealed, Party::admit_guards |
| Rules on items (section 7) | items::Order, pool, Party::{salt, join, step, verdict, abandon}, Coordinator::{ask, request, batch, fail} |

## Verified

With the feature sealed, the translated code follows a Lean version of the specification on plain and sealed profiles, as [theorems in Lean](../../lean/TIES.md#yedoma) show. All public calls of Party, Coordinator, Keygen and Host (Keygen and Host in the theorem `keys`) issue the same engine calls in the same order and give back the same results, refusals and states. This holds independently of what the engine returns, at every point where a step of that version returns (for the last call of key generation, only on points of the stated lengths and ranges). There are separate clauses for four calls:

- Party::sign_and_tell behaves like sign, and returns a hash precisely at a Release of an attempt that its run holds, that hash being the one kept for it (no witness reaches a Release);
- import::test_copy runs the split's tests on a key with the digest of import::keep, and compares tr (no witness shows a run at Release or a key that passes);
- import::holds passes if and only if the share matches the keys and the string both ends with its digest and contains the group, number and vectors of the share;
- import::matched passes exactly on the digest of the name, number and vectors found in the owner's string, which import::handed computes from the share.

Under stated laws on the engine's programs, runs and relays, the public calls of Party, Coordinator, Keygen and Host do not panic on any incoming bytes. The engine's translated code satisfies those laws within the limits of [its refinement proof](../seed-engine/README.md#formal-verification), with AES and alignment taken as external calls. The clauses on values do not extend to that code, nor is any program shown to be taken.

On values that satisfy the program's rules, code-to-model proofs link the following to [the Lean model](../../lean/ExactSeeds/Main.lean):

- circulant codes;
- circuits;
- sorting (places and payloads only where no cap is exceeded);
- the count of hints;
- nonces;
- the forms of a run, on several slots [as parts or factors](../../lean/ties/Refine/Yedoma/OnSlots.lean "Refine.Yedoma.OnSlots.gives") in [the model on slots](../../lean/ExactSeeds/SlotRuns/Main.lean) (except the masks of Fetch, bundles, covers, checks and the slot in which a vector is sent);
- the rules on items (one step at a time, with four differences in how items are dropped and attempts closed);
- the schedule (except senders, the check of a Verdict, the rows under a check and the names of streams).

[A further theorem](../../lean/ties/Refine/Yedoma/Apart.lean "Refine.Yedoma.Apart.streams") proves, under the same laws on the engine and on the state of the Lean version the code follows, two results. First, a holder names the streams of an attempt by the digest of the attempt's batch name and of the index that requests use for the attempt, which are the two values that label masks in the model. Second, two attempts of one batch differ in these values. The theorem makes no claim about the names of different batches, positions inside streams, pads or the labels of MACs.

A signature produced by the coordinator passes Verify. The model describes the parties over an ideal engine and contains no seals or guards. In the sealed form on slots, the code uses a seal, covered by no claim, to enforce the model's rule that Top waits for the honest approvers.

These are refinement theorems. They assert no security game, and they do not claim that an honest run signs or produces a key. They hold under 64-bit words, plain or sealed keys on all sets, and caps on the calls. The caps allow 2^32 batches at a holder. A holder under that cap has at most 4,351 items and attempts and, with plain keys, never emits the same salt twice in a row. The theorems also assume streams that contain enough good strings, which for the engine is a gap of at most 1,024 bytes. That gap is not proved for the hash functions and fails for a random oracle ([dense streams](../../lean/BOUNDS.md#s17)). The theorems cover pads and weights only within the first 2^56 bytes of their streams, which is the engine's cap ([pads](../../lean/BOUNDS.md#s48), [the engine's draws](../../lean/BOUNDS.md#s57)). SampleInBall reads 256 bytes, the same in the code as in the Lean version. Once these are exhausted the run closes, and only when they suffice is the challenge tied to the model's ([SampleInBall](../../lean/BOUNDS.md#s4)). The theorems leave aside the compiler, the translators, the models of Rust's standard library, the features instruction (on by default), lab and whitened, builds without sealed, wiping and timing.

The files `mutants*.tsv` list changes to this source that each break a proof, as well as harmless changes that break none. Most tests of refusals have a passing twin beside them. The tests cover:

- In the clear: the circuits against Decompose on edge cases, second names and largest numbers, the ranks of the codes on all sets, the sorting at each cap, and the tables and the count against MakeHint.
- On real batches: each output against its value in the clear, cheating dealers, false replies, short pools and key generation. They also cover signing under three standard verifiers in both schedules and on slots, and releases against the standard's acceptance of the nonce behind the points. On dealt keys and set-ups the tests of releases run among up to 16 holders, also on some messages that this pass refuses or takes by the least amount ([tests/e2e.rs](tests/e2e.rs)). On generated keys, opened from the stored shares, they run among up to 10 holders, and an ignored test runs among 25 ([tests/released.rs](tests/released.rs)).
- With lab's trusted party in place of batches: the standard signer's bytes on the same nonce, refusals in signing, and attacks that succeed when one rule is disabled. For Open from all online parties, the test shows that the sum opens without the absent honest party. It does not go on to the near places, but [the script for Table 6 of the proof](../calc/variants/exact_seeds_attacks.py) does. Four rows of the proof's table of attacks are guaranteed by the structure of the program or of its sets and have no twin here: the order of digits, no wire of a slot in a batch, the modulus p, and distinct members of the online set. An approver named twice has no twin either. Some tests check only refusals: those on the named online set under free and fixed profiles, those on too few approvers, and those on the pair of rules against two releases on one K.
- On the sealed form: attacks by clones, on set-ups, keys and batches that the holders run. On the plain form most of them reveal the key or a hidden value, and they fail when a good party is present. In one of them, a modified store or a later draw combined with a recorded request succeeds only on the plain form. Once all guards are cloned or the seal on Low is omitted, most of them also succeed on the sealed form. All holders are online in these attacks, and a replay that a clone refuses is scored as failed. The attack on a leader is also run under a named set of three out of four preparers. It succeeds with only those three and fails with two of them and the fourth. Other attacks try for a second release on one attempt, at the edge of the budget, for a free set and for this named set. Within the budget the good party refuses, and the checks stop clones continuing without it.
- Campaigns of changed messages run for 20 seconds, or for the time given in HOSTILE_SECONDS. In 20 seconds they try a sample of their cases, the smallest on real batches, and HOSTILE_SECONDS=0 runs all.
- On wiping: the stack after Keygen::{new, sealed, step, finish}, import::{keep, split, take, holds, handed, matched, test_copy}, Party::{salt, join, step, verdict, sign}, Batch::{step, finish} and Share::{encode, decode, fits}, in honest runs on six profiles.
  - Up to eight words may remain, or ten after import::split, whose arguments contain lengths.
  - Some calls leave public values: new, sealed, finish, take, salt and decode. After these calls, other words may also remain. These are words that are equal at the first two holders above their lowest byte, words that only one of those two leaves, pieces of salts, and everything that other holders leave there.
  - Freed blocks are searched for seeds, pairwise keys, shares and their stored forms, an imported key, the points of parts, low parts and gates, c s_1 and z. The search runs on four plain profiles (one with a circulant code) and on two sealed ones. It includes cases where a key generation, a batch or a run ends on a short reply.
  - Each listed change removing a wipe or the space of a vector trips a test (tests/mutants.tsv).
  - No change is listed for the wipes of frames inside a batch, which those of the engine and of Party cover. None is listed for the wipes of arrays on the stack either, or for single vectors of other values that a step forms along the way.
  - On its runs, ct.sh reports no block that this crate or the engine freed and that contains a secret.
- On x86-64 and x86-64-v3, ct.sh finds no branch, index or division on a secret in key generation, import, batches on leaders, on a circulant code and on slots, and both schedules with the band. It finds none in the example sealed either. All runs list places inside the ML-KEM library, which they do not judge ([common/kem](../common/kem/README.md) explains such reports).

## Limitations

- Every part of t is public. Any f + 1 stores expose the key, and persistent seeds let old nonces be reconstructed.
- Every preparer must answer each round of a batch, and a batch of 32 lasts between 121 and 155 rounds, or between 92 and 110 when parts are prepared in advance (up to one round more in batches of 64, the largest). In a run, every online party must answer each round.
- Aborts are anonymous. A single altered byte makes a batch fail along with the parts it carries, or closes a run along with its attempts.
- The coordinator chooses the preparers, the online parties and the approvers. A helper signs any message, even one its caller refuses; hence n_S - f honest approvals are enough to produce a signature. When n_S = T, every online party approves. A coordinator or signer can halt once it has seen a mark, the count or a response, and a single approval can produce several signatures on its message. A withdrawal made after a run's last Verdict may come too late.
- The sealed form holds only within a budget. Key generation requires an honest holder that is never cloned or reset; each later name requires one such party in its online set if that set is fixed, and fewer than 2T - M corrupt or cloned preparers if it is free. Under lean seals the corrupt or cloned holders number at most M less the number of slots, on each name and in key generation too. Every set of guards that any process has ever admitted must meet these conditions. A party whose store is [read later](../../proofs/resets-lift-seeds.md#8-a-later-fall-and-links) is treated as corrupt. A value of Keys draws fewer than 2^32 salts. Builds lacking the feature reject sealed Keys. Restarting all guards on repeated bytes exposes the key, as it does in the plain form, and a restore that rolls back the caller's counters does not keep their caps. The refinement proof addresses the form's steps, refusals and guards; it is silent on what seals hide and on this budget. The sealed form needs no extra round. For a later signature from batches of 32 to 35 attempts, it raises the bytes of the busiest party among 2f + 1 by 0.1 to 0.3% ([count](../calc/security/resets-seeds-costs-yedoma.py)), and on slots by 3 to 17% among 4 to 13 (0.9 to 4.5% under lean seals), as [the example seals](examples/seals.rs) counts on plans ([run](runs/seals.txt)). The [stored rows](../../benchmarks/designs/yedoma-2.md) among 13 show 21% and 6% on the bytes of an attempt, which include the noise of runs. Helpers additionally send Top. An approval given to any process is counted for its party, whereas a withdrawal does not reach a clone.
- The theorems apply to generated keys and to set-ups without a dealer. Import and dealt set-ups have [a separate proof](../../proofs/yedoma-imports.md#3-the-bounds-on-forgery), which is static and adaptive on all three forms of streams, quantum on streams from Keccak, and for one list in the sealed form. That proof holds for an owner that no one reads until it has erased the key and a dealer that no one reads, over ideal links. Its assumptions are the duties above plus eight rules: the count of splits in the 64 bytes; a digest at the end of the owner's secret key and of the key of its links, checked on every read; one form of streams for all splits of a key; a new erasure of strings and digest before each message or new split; a message to retire that names each share still stored; the seeds of the key and of the key of its links in the last erasure; whole writes at owner and holders, with [four rules for a disk that tears](../../proofs/yedoma-imports.md#6-erasure-never-loses-the-key); and, where bytes may be known, its rule on links. The only one of these the crate enforces is the digest on the secret key, which import::keep forms and import::split and import::test_copy check.
- Each holder keeps one seed per set of f other holders and expands all of them in every batch. With f = 8 this comes to 12,870 seeds among 17 holders, and to 735,471 among 25. There are codes for f from 1 to 8 and for f = 12.
- A party runs at most one batch and one run at a time. While it holds 4,096 items and attempts it does not join a batch, which lets a dishonest coordinator fill it up to 4,351 and block its batches until a list or the caller's discard drops some. A coordinator keeps no more than 1,024 attempts ready, taking up to roughly 2,600 of these places, and the pools of several coordinators count against one shared cap.
- Stored shares are rejected by a new version, and there is no migration of a key to it. As a result, the key ends once too few holders for a batch remain on its version. A new engine version also rejects stored set-ups.
- Wiping is best-effort. Timing leaks which strings a sampler rejected and which public test closed an attempt.
- The crate needs a 64-bit target. Faults in the caller's code can cause panics, as they can in the engine.
- On slots, every holder answers in batches and in runs. The crate does not provide runs among fewer parties on slots, packed Low and Release, a single part for the entire nonce, or any repair, refresh or move of the key. Where all holders prepare, one lost share or one lost store of Keys ends signing under the key.

**See also:** [Measured rows](../../benchmarks/designs/yedoma.md).
