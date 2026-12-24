# rime-wider

This crate is an implementation of the two wider forms of Rime that the [specification](../../specs/rime-wider.md) defines, and an unchanged ML-DSA-65 verifier accepts signatures from either. Key generation involves no dealer. A trusted dealer can stand in for it, and [a theorem](../../proofs/rime-wider-dealt.md#2-the-theorems) is stated for an honest dealer. Apart from [one run](../../benchmarks/designs/rime-majority.md#t17-n25-f8-family30000-keygen-whole) on a family of 30,000 holder sets, the benchmark rows at 17 of 25 use dealt keys checked on one signer set. For the ideas see [the page](../../ideas/test-split/rime-wider.md#a-ramp-key-under-an-honest-majority), and for the security arguments [the proofs](../../proofs/rime-wider.md).

- *Rime on a ramp.* A signing set is any T of N parties, and up to f < T/2 of all N are corrupt. The key is the sum of short pieces on a fine grid, one piece going to each set of N - T + 1 holders (in one row, to each set in a family drawn by hash). From its share each signer subtracts a public combination of secret estimates, each of which it derives to the same value as the other members of a small group, then tests what remains against a table that matches moments and responds under pairwise masks.
- *Rime with group estimates.* A handful of signers out of a large number sign, with up to T - 1 of all parties corrupt. The signers subtract from each integer piece its posterior mean given the estimates of the groups they belong to, and then apply the test of the original Rime.

The module `bound` adds *bound sessions*, an option that lasts for the lifetime of a key and survives copied states and repeated bytes so long as each list of signers, and key generation, has a *good* party: an honest one that is never copied and never repeats its bytes.

## Security model

The proofs take corruption to be static and to reach at most the row's f parties, treat the coordinator as untrusted and model hash functions as random oracles. The margins that Theorem 2 states are valid for at most 2^64 sessions under one key and for R = 1 run of key generation whose coins are opened. They shrink by one bit with each doubling of R. Dropping runs lets a coordinator raise R, and staying silent lets a single corrupt party raise it, without being identified. The crate counts nothing, and counting sessions, runs and deals across all restarts falls to the caller, as does capping the sessions that its party binds (signed or not), the runs on a description and the deals. On a dealt key the caller also counts Loads and caps them, since [the margins](../../proofs/rime-wider-dealt.md#2-the-theorems) hold only up to 2^53 Loads for each deal.

## Duties of the caller

### Secrets and fresh bytes

- Seeds are secret, as are the fresh bytes of each Commit and of each run and a dealer's 64 bytes. A party never derives its bytes from a request, and a dealer wipes its bytes and every secret derived from them when the deal ends, also if it aborts or is dropped.
- Fresh bytes go into each Commit and each run of key generation, and states and runs are never copied or resumed. Inside one process the types stop a state from being used twice, but they stop no fork and no snapshot. These are for the host (the machine or program, with its store and all processes on that store, that runs the party) to prevent, and bound sessions tolerate them only while a good party remains.
- A seed that is read at any time counts as a corruption under every key of its description, and a new key on the description does not recover from the theft. A party also counts as corrupt, for the life of the key, after a fault in a step or in the pieces, noises and estimates that stay in memory after the key check.

### Keys, descriptions and records

- Key generation goes through the steps in section 4.2 of [the proofs](../../proofs/rime-wider.md). A dealer may take its place, and an honest dealer is the subject of [a theorem](../../proofs/rime-wider-dealt.md#2-the-theorems), with the key check run on all signer sets or on one list for each party and key. Nothing may alter the enrolments on their way to key generation or the dealer, and each party loads against the row and the enrolments that it trusts. A caller of `load_checking` maintains one list of signer sets for each party and public key and calls `checked_in` only on sets in that list.
- The description (or the record, when keys are dealt) and each party's index arrive at the parties unaltered.
- At each Load, all parties run builds that form holder sets, groups, pieces, noises, keys, shares and the key check identically, since no call tests this, and no party runs a build that fails the test vectors. A second noise drawn on one group uncovers more of the pieces ([estimate](../calc/security/randomness-ramp-slow-routes.py), [attack](../experiments/attacks-earned/variants/ramp-sessions-one-noise.toml)).
- No seed is used for more than one description or deal, which no call enforces.
- Several runs on one description can certify several keys, all of which `check_record` accepts. For callers to know which key is meant, the group publishes the public key that it uses over a channel they trust, and they compare `Group::public_key` with it.
- The share from a run that is dropped or restarted before the last delivery is lost. On that account the group holds a key back until all N parties have reached `Next::Done` under one `Group::id` and have confirmed this over a channel that the group trusts. A dealt key stays unpublished until all N parties have confirmed, over such a channel, that `Signer::load` succeeded under one `Group::id`.
- The calling program takes a dealt record only from the dealer that it names, on an authenticated link, and files approvals by `Group::id`. A host machine refuses a second record under a public key that it already holds, in any of its calling programs, because `Signer::load` tests no seed against the key. No party approves or signs until all parties and the coordinator have compared `Group::id` over a channel that they trust: a false record that arrives first blocks the true one.

### Sessions and messages

- When it calls `on_reveal`, the caller names the message and context that it approves for the group of this `Signer`. It records approvals under the `Group::id` of the `Signer` it holds for this description or deal, and never under a published `Group::id`. If a calling program has no approval for that `Group::id`, it skips `on_reveal`, because empty strings approve the empty message. In [a test](../experiments/attacks-earned/tests/ramp_sessions_duties.rs), 4 of 8 sessions sign it, and when one calling program withholds its call, none do.
- The signer set is no argument of `on_reveal`. Applications that approve signer sets read the set out of the 8 bytes after the head of each Reveal request, before the call.
- When a call does not take a message that it is given, it returns the run or state (`Heard::Back`). The calling program keeps that value for the next message until a deadline that it sets, and then drops it. For a run the deadline is fixed before the run and leaves time for the Load of the slowest honest party.
- Across all of its keys and restarts, a coordinator never gives the same name to two sessions. The calling program records each state under its link, `Group::id`, party and the head it is waiting for. It does so because other coordinators can copy a name and because a head identifies neither the receiver nor the key. It records no approval under a name, and it meets a repeated Commit with the stored reply or with silence.
- An observer can use heads to test guesses at the message ([test](../experiments/attacks-earned/tests/ramp_sessions_duties.rs)). Since anybody can compute a frame or a head, replies are placed by the authenticated link they arrive on.
- The calling program discards any entry that `Relay::takes` refuses and continues to wait, because a relay that [tests no signature](../experiments/attacks-earned/variants/ramp-keys-relay-signature.out) allows one late or badly signed entry to end all runs. During round 1, an entry from some other run on the same description passes and ends all runs without identifying any party ([test](../experiments/attacks-earned/tests/ramp_keys.rs)). That is why the calling program forwards to the relay only round-1 entries that came in on the links of this run.

### Bound sessions

In bound sessions, `on_offer` and `on_commit` each take fresh bytes. A repeated request receives the stored reply or nothing. The host caps and discards offers and states using a clock outside its image. It also counts sessions and runs outside the image, over all copies. A copy that resumes a run of key generation does not start a run, so no cap on runs catches it. Hence a calling program whose image may be copied or restored during key generation keeps [the journal (J)](../../specs/rime-wider.md#bound-sessions) of the replies its runs take, outside the image and one for all processes of its party on a description. The crate provides no call for this. A caller approving sets reads `bound::Committed::set`. With these measures in place, [Theorem 3 on copies](../../proofs/resets-glaze.md#32-the-game-and-the-theorem) has only two requirements. Key generation and every list of handles must include an honest party whose run, offer and state never have a second holder. A copy must run the same build as its original. The theorem is static and classical and applies to a generated key on the ramp.

## Building and running

```
cargo run --release -p rime-wider --example demo [T N [FAMILY [groups]]]
cargo test -p rime-wider
cargo bench -p rime-wider --bench rows [-- quick | CELL]
cargo bench -p rime-wider --bench big [-- 65 | 87]
cargo run --release -p rime-wider --example many [T N KEY SIGNATURES]
bash check.sh reference rime-wider-rows rime-wider-family
```

On the ramp the demo accepts 7 10, 9 13 (the default) or 13 19. It also accepts 3 10 0 groups, 3 25 0 groups or 3 64 0 groups. It cannot handle the rows 17 25, 17 25 30000 and 5 25 0 groups (see [Limits](#limits)). The `bound` example does the same with bound sessions. Over many signatures on a dealt key, the `many` example reports mean bytes, sessions and rounds ([runs](runs/many.txt)). The `big` benchmark times a key from `big` at 17 of 25. The final command checks the rows in the source against the script that computes them (vectors/pins.py).

Among the benchmark cells are ramp-9-of-13 (and its bound form), bound-ramp-7-of-10 and groups-3-of-10. The cell ramp-17-of-25 reaches a peak of 9.3 GB on 4 threads, 9.7 GB on 16 and 10.0 GB on 25, of which 8.3 GB goes to the pieces of the one party that keeps them ([runs](runs/memory.txt)). If keygen=whole is set, the cell ramp-17-of-25-30000 generates its key itself. On 25 cores that generation lasts [approximately 94 minutes](../../benchmarks/designs/rime-majority.md#wall-keygen-t17-n25-f8-family30000-keygen-whole).

## Correspondence with the specification

| Step of the specification | Function |
|-|-|
| Rows and tables | Row::find, Row::find_form, Row::groups; params.rs, tables.rs |
| Holders, groups | family::holders, family::groups; lists::all, labels::sets |
| Piece, Noise, Key | piece::piece; Signer::assemble, party::noises |
| ShareAndRest | share::shares_and_rests (the key check), share::share_and_rest (Flag), share::piece_weight; with group estimates, posterior::weights and share::residuals |
| KeyCheck, Load | keycheck::passes (own::key_check for Rime's); Signer::assemble, Signer::checked_in |
| Enrolment, description | enrol, describe |
| Key generation | KeyGen::start, KeyGen::on_reply (reply); Relay::takes, Relay::round |
| Record | group::record, Group::read |
| Deal, and loading a parcel | deal; Signer::load, party::opened |
| Cell, Open, Steer, Combine | padded::high, padded::open; steer::steer from all-live; coordinator::combine, on PublicKey::assemble_for from mldsa |
| Heads, (V8) | named.rs |
| Commit, Reveal, Flag, Respond | Signer::on_commit, on_reveal, on_flag, on_respond (commit, reveal, flag, respond in party.rs) |
| Accept | accept::entry, accept::accept (own::accept for Rime's) |
| Coordinator | Session::ask, committed, reveal, revealed, flagged, responded |
| Bound sessions | bound::describe, relay, KeyGen, check_record, deal; bound::Signer::load, on_offer through on_respond; bound::Session (the bound.rs files in keygen, labels, named and party) |
| Shares and rests for other crates | parts::load, parts::share, parts::key, parts::pair_key |
| A relying party's check of a key | check_record |
| Keys for benchmarks, checked on some sets | parts::load_checking (refuses other sets from Reveal on) |
| Keys with every group of each size (section 11), for a crate that runs its own test (made for Glaze's larger sizes; Glaze's tests and benchmarks call it, in code/glaze/core/tests/common) | big::deal, big::partial, big::finish, big::weights |

## Verification

### Lean

Lean proves that the code refines the specification on every one of its nine rows. No security game for these designs exists in Lean, and the proof leaves out big.rs, posterior.rs and ML-KEM. The theorems are stated in Refine.RimeWider (lean/ties/Refine/RimeWider) and, for bound sessions, in Refine.RimeWiderBound. There the specification is written as functions over exact integers. The one exception is the means of section 10, which these functions compute mod 2^64 in the form the code stores. These functions contain the Load behind `load_checking`, for which the specification has no counterpart. The hashes, ML-DSA-87, ML-KEM and the weights of posterior.rs are left as arbitrary functions returning values of the standard lengths, provided the weights do not read the bound-sessions marker in the row's name. Four rows draw a family, one of holder sets and three of groups. On these rows the stream is required to fill its sets. For holder sets and groups alike, the model treats the stream as unending, and a set it leaves unfilled comes out empty ([bounds](../../lean/BOUNDS.md#s45), [for groups](../../lean/BOUNDS.md#s46)). At SHAKE256 the theorem fills in [Laws.lean](../../lean/ties/Refine/RimeWider/Laws.lean) proves that all sets are full. [tests/laws.rs](tests/laws.rs) tests the law on the weights at all parties of three rows, with a slow test for 3 of 64. For 5 of 25 it tests only that the ratios of variances and the weights on 36 held sets do not read the marker.

| Rust | Theorem | What it says |
|-|-|-|
| Row, Group::read, enrol, describe, deal, Signer::load, check_record, KeyGen, Relay, the calls of named.rs with the steps under them, parts | refines | Each call returns on all incoming bytes, on states that the crate made, and gives the specification's reply, state and refusal. The rest subtracts a function of the party's own estimates. A loaded party has passed the key check in every signer set that holds it, and a party from load_checking in the listed sets. That party refuses other sets from Reveal on and at share. A state that comes back is unchanged. One name of a key must have one row, and the lists of sets of load_checking and checked_in have under 2^31 entries. |
| hash.rs, labels.rs; identity, sign and verify in ext.rs | hashes, verifies, carries, hostVerifies | The bodies are cSHAKE256, SHAKE256, ExpandA and ML-DSA-87, with loops cut at the bounds of mldsa and the test on [blank](../../specs/definitions.md#reports-and-committees) keys in verify. With them each signature that a session gives passes Verify of FIPS 204, whatever the parties sent. That such a session signs is shown by tests alone. |
| none (the specification alone) | adds, own, rests, modelled, widths, bounded, exact | The shares of a signer set add up to the sum of all pieces. The sums behind Lemmas 2 and 4 hold at all rows, and at the eight rows with all holder sets the shares, rests and estimates are those of lean/RimeWider. The five rows that draw no family meet its premises on widths, but no bound of that model is carried to the code. 64 bits hold the means of section 10 whole for weights of size up to 2. |
| none | plain, picks, short, cancels, images, passes, readsBack, delivers, agree, relays, sealed | A rest that passes the matched key check leaves the pad its reserve at each pick. Masks cancel, honest openings on one view pass their test and give the record of the sum of all pieces, and a record reads back where ExpandA ends on the seed of its matrix. Where, besides, decapsulation inverts the dealer's encapsulation, a parcel gives the seeds of one key. A reply of the relay passes (V2) at each party that took its earlier replies and whose own entry it holds. A parcel that opens under two records of one row has one seal for both names, and each other seal is refused. |
| none | apart; RimeWiderBound: inputs | The listed values of pieces and keys, sessions, key generation, the dealer and bound sessions are H of their listed parts under labels of their own. The labels differ, and at the lengths of the crate's types an input fixes its parts. |
| a session of each form; a key generation | rampRuns, groupsRun, keysRun, met, decides, fit, naming | At toy functions, with an all-zero key and identity signatures that always verify, runs at 7 of 10 and 3 of 10 reach a signature, and one at 7 of 10 a checked record. In the specification, on one group, context and message, the heads of an honest signer after Reveal are those of the coordinator, which names a signer only under the heads of the step. A party names no signer at Flag, and no coordinator whose own test passed the seeds. A round of the relay names a party only at (V5), on entries that it took, and the control drops meets both refusals of the relay. No theorem says that an honest party is never named. The laws on outside calls can be met with SHAKE256. |
| the four files bound.rs, but Signer::stored | RimeWiderBound: refines, hashes, verifies | Each call returns on all incoming bytes, on states that the crate made, and gives the specification's reply, state and refusal, if the weights of posterior.rs do not depend on the marker in the row's name, and under the limits of the first row on names and lists. The five hashes are cSHAKE256 under their labels. With these bodies, each signature that the coordinator gives on a group from read or check_record passes Verify of FIPS 204, whatever the parties sent. No theorem says what the option gives against copies or repeated bytes. |
| none; a bound session of each form; a key generation | RimeWiderBound: shares, uncovers, fit, gated, apart, rampRuns, groupsRun, keysRun, decides | In the specification, a party that takes the requests of a coordinator that keeps its set and handles and holds T digests, on its context and message, has its ssid, covers come off where pair keys and ssid agree, Flag names no signer and refuses where (V13) fails, and the reads of each form refuse the names of the other. At toy functions, with the key, handles, ssid, gates and covers all zero and identity signatures that always verify, runs reach a signature on a dealt key and a checked record. No theorem says that a cover hides a seed or that a gate is hard to guess. |

Like the code, the model draws the challenge from no more than 256 bytes of its stream. If those bytes run out, a pick keeps a challenge of fewer than 49 terms, on which the coordinator assembles no signature ([bounds](../../lean/BOUNDS.md#s3)). The same bound applies to Verify in the signature theorems ([bounds](../../lean/BOUNDS.md#s4)). The loop in `labels::sets` is unbounded. The claims cover it on streams that fill its sets ([premise](../../lean/BOUNDS.md#s56)).

Outside the Lean model lie the compiler, the translators and their models of the standard library and of num-bigint, ML-KEM, the rows of `Row::groups`, allocation, timing and wiping. That a state or an offer is used once, that a failed (V13) consumes the state, and that a key of one form stays out of the calls of the other are left to Rust's moves and types and to the tag in a parcel. Fresh bytes are up to the caller. Lean proves nothing about rates, agreement of honest runs, blame, or what bound sessions give against copies. Nor does it prove the counts over a drawn family, what Rime's own key check gives, that the weights of posterior.rs are small or near the posterior mean, how near the sampler is to its exact distribution, or that an entry of round 5 or the seal of a parcel binds or hides.

mutants.tsv gives ../tools/mutants.py a list of small changes. Each of them makes Refine.RimeWider.Main fail, whereas the harmless edits listed in the same file leave it intact, and some of those do not change the translation. mutants-bound.tsv and mutants-bound-hash.tsv list further changes, this time against Refine.RimeWiderBound.Main: each breaks it, and the harmless edits in these two files do not.

Within the model that the lemmas state, Lean proves parts of the lemmas about what the estimates reveal, in [lean/RimeWider](../../lean/RimeWider/Main.lean). These parts are groupPosterior (Lemma 1's posterior and width), the split underlying Lemma 3, and rests (the sums underlying Lemmas 2 and 4). Part (a) of Lemma 1, that the noises stay hidden, and the change of variables are proved only in [the proofs](../../proofs/rime-wider.md). [Refine/RimeWider/Core](../../lean/ties/Refine/RimeWider/Core/Main.lean) contains the two lattice steps of Theorem 2, taken at the numbers, tables, test and key check of the tie's specification. These steps appear as hidden (Lemmas 5 and 10, on the four rows with all holder sets) and as released, splits and lost (Lemmas 9 and 4 and the loss of Game 9, on all five rows). No game connects the two.

### Tests

The tests compare the integer test with exact arithmetic, each rest with one computed from the estimates, the shares with the key and its fraction, the rows of group estimates and two counts of each family of groups with the output of [rime_wider_rime_rows.py](../calc/variants/rime_wider_rime_rows.py), the first five holder sets of the ramp's family with those of [rime_wider_ramp.py](../calc/variants/rime_wider_ramp.py), and each table with a digest of the entries it contains. The bounds of the tables are certified by [a script](../calc/variants/rime_wider_tables_certify.py), while [a second](../calc/variants/rime_wider_tables_bound.py) computes a bound on the same term in double precision.

In addition, the tests show the following: a rushing party's late changes to its opening are refused; it plants a key when every honest run repeats its bytes; a seed revealed in one run opens no pad on another view; a dealer that seals different seeds for two holders ends the run, with no party identified; a description must contain the keys belonging to each party, and no repeats; a signing state can be used only for the key and the party it was made for; and late, repeated and misfiled messages of a session, and replies of the same kinds in key generation, identify no party and use up no state (tests/border.rs, with tests/mutants.tsv for ../tools/test-mutants.py). Finally, they show that the key is revealed when all signers repeat their bytes.

tests/bound.rs stages copies and repeats with one good signer present: a second Flag, a seed on a session that some parties have not bound, a nonce in a new list, and snapshots of different lists. Bound sessions refuse all of them, and in the plain form every one succeeds. The vectors for complete runs are stored in vectors/runs.txt and bound.txt, and the vectors for deals in dealt.txt.

## Limits

### Cheating and blame

A false commitment, accept bit or response identifies no one, and openings in key generation go unchecked against the pieces. This lets a corrupt party spoil a key for honest signer sets without being identified, and keep over that key a veto that a test signature need not reveal. If every honest run of key generation is copied or repeats its bytes, one corrupt party plants a key held by that party and no other. [A test](../experiments/attacks-earned/tests/ramp_keys.rs) exercises spoiled keys, the veto and a planted key. One approved session is able to produce two signatures on its message; in a test, [8 sessions of 40](../experiments/attacks-earned/tests/ramp_sessions_duties.rs) do so.

Where sessions are bound, a false gate ends the session with no one identified; a process that holds an offer for a later session is open to any copy on that session; an image that can be run more than once is vulnerable on each later list; a copy can get its party identified; and one list with no good signer can reveal the key, even when all its signers are honest. [A test](../experiments/attacks-earned/tests/ramp_sessions_bound.rs) exercises each of them: a held offer, an image, an identified copy and a list with no good signer.

### Secrecy

State left by a failed or stalled run must be given the same secrecy as the party's seed. Pair keys, masks, noises and nonces must remain secret at all times, and none may be revealed to assign blame. A party of an unused or retired key must be kept as secret as a party of a live key, since runs on repeated bytes can certify two keys on the same seeds.

### Cost of the key check

For each party, the key check covers all C(N - 1, T - 1) of its signer sets. With the check, key generation needs roughly 4 minutes per party at 13 of 19. At 17 of 25 its single run on the family lasted 94 minutes (measured: [13 of 19](../../benchmarks/designs/rime-majority.md#cpu-party-keygen-t13-n19-f6), [17 of 25](../../benchmarks/designs/rime-majority.md#cpu-party-keygen-t17-n25-f8-family30000-keygen-whole); the ignored test key_check_time in [src/tests.rs](src/tests.rs) times a sample of sets). With all holder sets, a party holds 735,471 pieces of 11 KB (8.3 GB) and would need around four days for its check ([a projection from 48 sets](../../benchmarks/designs/rime-majority.md#cpu-party-keygen-t17-n25-f8-run-the-key-check-projected-from-48-sets)). Unless keygen=whole is given, the benchmark at 17 of 25 deals its keys and checks them on their one signer set. When it uses all holder sets, the benchmark first streams the pieces a single time for its one set, keeping that set's share without a `store` row. It then leaves the pieces with one party. At every Flag that party makes a pass over all of its pieces, in the same way as a party from Load ([under 3 s](../../benchmarks/designs/rime-majority.md#cpu-party-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces) a signature).

Posterior weights use public data only and are computed in floating point. For 5 of 25, Load solves a 10,626-row system for roughly 10,600 groups. Key generation has not been run at 5 of 25, nor at 17 of 25 with all holder sets. The benchmark includes the 5-of-25 row only if that row is named. Outside the benchmark, the row runs in the ignored test of tests/largest_groups.rs ([run](runs/largest-groups.txt)). That test loads a dealt key for six of its 25 parties and performs the full key check for each, which comes to 10.9 GB in total (peak 10,607,736 KiB) and 1.8 hours per party.

### Duties of callers of the lower-level calls

Rows of `Row::groups` and keys of `big` go without a key check, and the duties of sections 10 and 11 of the specification therefore fall to their caller. A caller of `Row::groups` tests Lemma 1's condition and runs a key check of its own, on all signer sets that may sign and before the party reports or signs. Before any value leaves, a caller of `big` checks all named rests. It takes a new seed if one fails, and carries each share and rest to its party in secret. The dealer of `big` stands in for key generation in tests and benchmarks, and no theorem on Rime covers it.

### Memory and wiping

A restart loses the share of a party from key generation, because such a party lives only in memory. The benchmark row `store` counts the bytes of its seed, its counts of runs and sessions, its secrets and tables in memory, the description, the record and the certificate. With bound sessions it also counts an offer held for the next session. Dropping wipes secrets, along with any ML-DSA public keys that a call recomputes, since a fault can affect those keys. Because copies of a deal's ciphertexts and record are public, the deal frees them without wiping them. On a best-effort basis, calls made by a party or by the dealer run in frames that are overwritten when they return, and a call that makes or loads a key needs over 1 MiB of stack for this. The copies that `big` returns are plain. It falls to the caller to wipe them, as it does to wipe the seed of `big` ([test](tests/big_freed.rs)). `enrol` also returns a plain copy. A recomputed value can be affected by a fault. For that reason, a caller that runs `enrol` or `big` again on its seed checks the new result against the first (for `big`, the key, t0 and u_0), does not send it, and wipes it ([test](tests/freed.rs)).

### Hostile tests

The hostile tests (tests/hostile*.rs) are limited to 7 of 10 on the ramp and 3 of 10 with group estimates. Within the default time they run a sample of their cases. At each load they alter, swap and replay messages, descriptions, records and parcels in transit. In two more tests, a corrupt party alters the body of its entry in each round and signs it, in both forms ([tests](tests/hostile_keys.rs)).

### Records

[Group::read](src/group.rs) takes its record on trust. Because the origin of a [dealt](src/dealer.rs) record is public, a false record on the trusted row still makes a load list the holder sets. That list can reach 16 MB, or C(25, 9) = 2,042,975 sets of 8 bytes at 17 of 25 ([test](tests/costs.rs)). Since the enrolments are public, dealing to them on the trusted row is open to anyone and costs a full Load ([test](src/tests_mechanisms.rs)).

## See also

[Benchmark rows of this crate](../../benchmarks/designs/rime-majority.md).
