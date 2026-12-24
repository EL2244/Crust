# glaze-helped

This crate implements [Pingo for helpers and larger groups](../../../ideas/test-hidden/pingo-wider-check.md) on top of the [pingo](../shared) crate, following [its specification](../../../specs/glaze-helped.md). The N holders of a group share one ML-DSA-65 key, and an unmodified FIPS 204 verifier accepts the group's signatures. Any T_0 of the N holders can approve a message, for f + 1 <= T_0 <= N, with at most f of all N holders corrupt. At T_0 = f + 1, this means all approvers but one may be corrupt. Each signature involves a signer set of T = 2f + 1 holders. Members of that set who do not approve are the *helpers*. They carry out all other steps: drawing nonces, or checking other signers' scores on shares derived from seeds.

The key is a sum of short pieces. Those pieces may be held by all groups of one size (a *ramp*), by disjoint *teams*, or by pairs and the sides of a *triangle*. Key generation derives the pieces from seeds that all groups of g parties hold. Twenty settings (rows) are supported, ranging from 3 of 5 at the low end to 9 of 17 at the high end, or 9 of 25 on teams.

Two modules have their documentation in other READMEs. In [`ahead`](src/ahead/README.md), helpers leave before the message arrives. In [`dealt`](src/dealt/README.md), provers deal their own masks among 25 parties. What follows mainly concerns the form with online helpers on seeds. Exceptions are the parts on keys, size, features, the sample calling program, the vectors and `tests/mutants.tsv`, and any passage that mentions other forms. There are proofs for [helpers](../../../proofs/pingo-wider-check.md) and for [keys and rows](../../../proofs/glaze-helpers-whole.md). For the terms used below, see the specification.

## Running

    cargo run --release -p glaze-helped --example demo                # 3 of 5 on a ramp
    cargo run --release -p glaze-helped --example demo -- stock 9 5   # ramp | teams | triangle | stock, N, active signers
    cargo run --release -p glaze-helped --example host                # the same through the sample host
    cargo run --release -p glaze-helped --example keys                # the share of keys that pass the key check
    cargo test -p glaze-helped --all-features
    cargo bench -p glaze-helped --bench rows -- quick                 # or 5-of-9, 9-of-17, 3-of-5 key=stock, ...

## Correspondence with the specification

| Part of the specification | Code |
|-|-|
| Rows, the head of a description, level, pieces, carriers, sets that can be active (sections 3, 4) | `rows` |
| Roots, pieces, noises, shares and rests (4) | `pieces` |
| Key generation and Load (4) | `keygen` |
| Record, store, places and values for a signer set (4, 5) | `key` |
| Name, Coins, Roots, Toss, Ready (6) | `session::Pool::{name, start, coins, roots_due, roots, toss, ready}` |
| Commit, Reveal, Score, Prove, Answer (6) | `session::Pool::{commit, approve, help, score, prove, answer, close}`, `nonce`; `Pool::ahead` takes points of masks before the message and changes no byte |
| Approve from outside (6) | `key::Store::approve` |
| Request of Name, content, approval keys (6) | `names` |
| The coordinator and Combine (6) | `coordinator` |

## Assumptions

The security theorem depends on the following assumptions:

- MLWE with continuous errors on Gaussian pieces, or the MLWE of ML-DSA-65 itself on stock pieces;
- SelfTargetMSIS for ML-DSA-65;
- ML-KEM-1024 and ML-DSA-87 in key generation;
- SHAKE, cSHAKE and SHA3 as random oracles;
- static corruption and a classical adversary;
- no cloned or reset state;
- counts that no code keeps.

The value t = A s1 + s2 is public in full.

## Obligations of the caller

All the obligations that [pingo](../shared) sets out for its plain form stay with the caller: descriptions, long-term seeds stored with their did, fresh bytes, runs, strings on disk, the naming of a kid, the kid for `verify`, builds, pools and memory. Several descriptions may use one long-term seed, as [a proof for forgery](../../../proofs/pingo-helpers-committees.md) permits under four rules of hosts, (HR1′), (HR2), (HR3′) and (HR4′). One of those rules is the obligation about did given below. No bound covers the strong form beside several descriptions, and a seed that serves again cannot be erased and counts as corrupt in each description once it is so in one ([duty 2 of the specification](../../../specs/glaze-helped.md#8-what-opens-and-what-the-caller-must-ensure)). Beyond these, the caller does the following.

- It does not run any step of pingo, or of any other form, on a store, seed or share of this key. This crate enables pingo's `parts` feature, and that puts the duty on the caller.
- It writes a number into 16 of the 64 bytes given to `Pool::name`. No two calls on the same store may share this number, even across processes, and stores on one source must not use the same number. The number is durably raised before it is used, and the call stops if the number cannot be read. No restart or restore may roll the number back, and no process may be restored from a snapshot.
- When it chooses T_0 and the lists, it counts f over all N holders, and it counts a host that runs k parties k times.
- It chooses the signer set. On teams and on a triangle, it also chooses the active signers of a pool (`Store::key`).
- It passes to `Pool::approve` only an `Approval` that its application issued. The did, kid, set and party must be taken from the record that the application keeps. The did must come from the trusted description, never from a `Group` or a store. It keeps no `Approval` across a restart. Since one `Approval` is valid for any number of blocks and for any set of approvers, with the coordinator choosing among the signatures, the caller must not use the bytes of a signature as a seed or an identifier.
- It passes to `Store::approve` only an `Outside`, a type other than `Approval` that is never constructed from one. The did, kid and party of an `Outside` must come from the application's own record of the description for which it approves, and the did never from a `Group`, a store or the record of kid. The approval keys that the call returns cannot be revoked, and they apply to all later blocks on this message under this kid. `Plan::close` builds a key that excludes them. A key of that kind admits a set of approvers only if T_0 plus the number of teams that the set misses is at most T.
- It enters each description for just one group, and for life, whether or not its descriptions share a long-term seed. None of the calls tests this. Otherwise another group can present the same description as its own, and approvals of either kind given for that group carry the did and kid of this key.
- It closes each block that falls short of the end of Answer. With no approval needed for `Pool::help`, anyone who can send requests can drive a signer through all of its steps on secrets.
- When acting as coordinator, it checks the opened seeds with `Coordinator::opened` before sending the Score request. If that call fails, it discards any approval keys it has kept.
- It uses each coordinator for a single pool, and calls `named` on it once, before any of its other steps.

The `host` example runs [a sample calling program](tests/common/host.rs), which meets the obligations on disk, builds, restarts, approvals and pools, apart from a restore of its folder.

## Verification

The source of the form with helpers online has a translation into Lean. Refinement proofs in lean/ties/Refine/PingoHelped show that this source computes a Lean text of the specification on 64-bit words and on the twenty rows, and never panics. These theorems match the code against a Lean text of the specification. No security game or bound on an adversary occurs in them. The argument for the security of a row is in the paper proofs [about keys and parameter sets](../../../proofs/glaze-helpers-whole.md#3-the-rows) and [for this code](../../../proofs/pingo-helpers-as-specified.md#5-the-code). The second is conditional on premises about the compiler and the translation, doubles, time, ML-KEM, ML-DSA-87 and a bound on the steps of the rounding.

| Rust | Theorem | What it says |
|-|-|-|
| calls of pingo that read a row | parts, engine, keyCheck | On these rows, derived numbers, turns, score, relation, engine (also with T' in the field for T) and key check give the model's values, in stated ranges. |
| `nonce` | draws | `build` is the model's program Nonce on the words of its stream, if samplers and shape lie in stated ranges and each rounding ends within 2^56 turns. No law of a value is shown. |
| `session::Pool`, `names` | session, ownCalls | If engine, draws, rotation and steering compute some functions in stated ranges, each call but `stored`, on any bytes and in any order, gives the reply or refusal of the text of section 6, unless a call below it or the draw of a score does not end. Two calls of the public rotation take proposals from IEEE doubles, and that they give the integer program's values is a premise here, which is tested and is proved [on paper](../../../proofs/pingo-code-forms.md#5-twist-and-matrix-in-doubles) for IEEE doubles. |
| the text of section 6 | rules | On one ready pool, each of the five steps from Commit to Answer replies at most once on a block, and only after the step before it (an idle signer takes Reveal and Answer alone). Reveal binds the approvers and the message digest, at an approver its own. The clauses are on these five steps alone. |
| sequences of calls on `session::Pool` | traces | On the terms of session, over each sequence of calls on a pool that `name` gives, each of the five steps replies at most once on a block. Score, Prove and Answer reply only after a reply of Reveal on this block, on a set of approvers that passes (A2): of `approve`, with the party in the set and an approval that names the did of the key's group, kid, signer set and party, or of `help`, with the party outside the set. A sequence runs on one value of the pool, so nothing is said across copies, and no theorem says that a signature needs an approval. |
| `coordinator` | desk, combining, opened, and stored for `new` | On blocks that it committed and on any replies, each call but `names` gives the value or refusal of the text, and FIPS 204 accepts each signature that it gives on the context and message of the session, on a group from `verify`, after one call of each step and if ExpandA ends on the key's seed within 336 candidates for each entry. No claim says that honest replies give a signature. |
| the texts of signer and coordinator | honest | For signers that read one list of seeds, single steps pass from named states, up to the sum of the responses. No claim joins them into one run, or says that the engine, Roots, Score, the window, Prove or the coordinator's `reveal`, `scored` and `proved` pass. |
| `rows` | planning | The tables are the rows of the text, `Plan::read` takes any bytes, and levels, pieces and sets are those of section 4. |
| `key`, `pieces` | stored, composed | `Group::read`, `places` and `Store::approve` take any input, and `Store::key` refuses a wrong set, a failed draw or a failed key check (an idle signer of a named set runs none of them), and otherwise gives the seeds, shares and shapes of the text, unless the stream of a stock piece runs short. A loaded key meets the premises of session, on the terms above. No claim joins the public key of a loaded store to its pieces, and no theorem says that honest parties reach a key or a signature; whole runs into the stock verifiers show it. |
| `keygen` | keying, rounds, reloading | If ML-KEM and ML-DSA-87 compute some functions, each call but `enrol` and `digest` (claimed in the tie of pingo), on any bytes and for `describe` on a valid plan, gives the message or refusal of the text of the five rounds, unless a stream runs short. In this text masks cancel on equal roots, and the string of round 5, filed under the kid of its record and its party, loads under a certificate that verifies, if the description passes (G0) and names and seeds have their lengths; no claim shows this for a run from round 1. The text leaves out the test of the level in `start` and `load`, which a valid plan passes. No claim says that a run passes round 3. |

Among the premises of these theorems are bounds on steps and bytes, [listed with the others](../../../lean/BOUNDS.md#s38). For the draw of a nonce, here as in pingo, each rounding is taken to end within 2^56 turns. The coordinator's claim that FIPS 204 accepts takes ExpandA to end within 336 candidates for each entry. Like the code, its verifier reads at most 256 bytes for the challenge ([bound](../../../lean/BOUNDS.md#s4)). That step needs no premise, since each challenge that steering picks is proved to reach its full weight inside these bytes.

Separate tables cover the modules `ahead` and `dealt`. The refinement proofs do not cover the following:

- `Pool::stored` and `Coordinator::names`;
- the getters of plans, keys and stores, and `Plan::held`;
- the features `dealer` and `lab`;
- ML-KEM, and the calls into ML-DSA-87, which the tie of pingo covers;
- the two calls of the rotation that read floats.

These gaps come on top of [what any proof about code leaves out](../../README.md#what-does-verified-mean-here). The translation does not model wiping, and treats wiped boxes and lists like unwiped ones. The claims on single calls also hold on cloned pools and repeated bytes, so they give no protection there, and `traces` says nothing across copies. The files `mutants*.tsv` and their counterparts for `ahead` and `dealt` list two kinds of change to this source: changes that each break a proof, and harmless ones that break none.

## Tests

- **End-to-end runs.** End-to-end runs on all kinds of key finish with signatures that the stock verifiers accept (`tests/session.rs`).
- **Runs of the translation.** Built against a fast copy of the library, the translation replays in full five runs of the vectors with helpers online, from key generation through to a signature ([the script](../../../lean/ties/test/pingo-helped-run.sh)). The runs use an ML-KEM bundled with the test, the Keccak permutation in C from mldsa, and integer programs for the rotation instead of floats.
- **Reference program.** [A second program](../../../specs/reference/glaze_helped.py), written from the specification, recomputes for some keys the descriptions, records, stores, shares, rests, seeds, pid, ct and approval keys (`bash check.sh reference glaze-helped`).
- **Vectors.** End-to-end runs are frozen in [vectors](vectors), which [another program](reference) replays in all forms on honest messages (`helped-runs`, `helped-ahead`, `helped-ahead-steps`, `helped-dealt`, `helped-far`), except for the runs of dealt-generated.txt.
- **Refusals.** For each row of the input tables there is a test of refusal, paired with a twin that passes (`tests/keys.rs`, `pools.rs`, `refusals.rs`, `src/keygen/tests.rs`). Test (N2) is left to pingo's tests. Since no seed is known that leads to a void rotation, a flag under `lab` mocks one instead.
- **Hostile parties.** `tests/plays.rs` scripts the moves of a lying coordinator. Tampered messages trigger no panic (`tests/hostile.rs`, `hostile_keys.rs`).
- **Obligations of the caller.** The sample calling program exercises them with a restart before each step, with damaged files and with a repeating source (`tests/host.rs`).
- **Compilers.** Rust 1.95.0, 1.98.1 and 1.99.1 all reproduce the vectors (`tools/compilers.sh`). With Rust 1.99.1 they are also checked for the native processor and with optimization turned off.
- **Mutants.** `tests/mutants.tsv` records small changes that the tests detect (`python3 tools/test-mutants.py glaze/helped --skip copies_are_in_step`). If no feature is enabled, the vectors in isolation catch only a small fraction of the mutants that run.

## Limitations

### Keys

If any N - g + 1 stores leak, at whatever times, the key can be reconstructed from them. On seeds, at N = 2f + 1, these are f + 1 stores. On teams, one store from each team also gives the key.

In key generation, one corrupt holder is enough to spoil a key undetected or to hold a veto. Key generation cannot go ahead unless all holders take part, and any holder can abort a run once it has seen the key.

Stores admit neither repair nor relocation, so when N = T, the loss of one store brings signing to an end. No key kept outside a store goes into its tag, so anyone who can write a store is deemed to have corrupted the party it belongs to.

### Approval

When T_0 = f + 1, signing goes through on one honest approval, and the helpers learn the message digest. Whenever T_0 does not exceed N - T' + f + 1, or T - T' + f + 1 on a closed key, the stores of the f + 1 keepers of a block can sign with no honest approval, even when those keepers do not hold the key.

### Pools

In each block all T signers answer, and a failed test singles out no one.

If a pool is recorded, the stores of any f + 1 of its signers can open its masks at any later time. When teams are used, the recorded releases of such pools then give the key to whoever holds these stores. With six teams among 25, this takes about 350 recorded releases on the stores of five active signers, and 6,000 or more on those of two active and three idle signers<sup>[measured, the second count scaled](../../experiments/attacks-pingo/tests/helped_online.rs)</sup>.

Cloned states and repeated bytes have the same consequences as in pingo's plain form, except that no approval is involved here: two answers with the same nonce reveal a share. Repeated bytes at `name` amount to a clone on all rows except ramps with T' = f + 1. On the other rows, a repeat need not get past any honest idle signer's check. On those ramps, a repeat goes through only in turns whose idle signers are all corrupt, and the key falls to such repeats after about 2^28 signatures.<sup>[computed](../../calc/security/randomness-pingo-rests.py), in [the counts for Pingo](../../../security/randomness-joint-test.md#key-recovery-from-latents)</sup> Pingo's bound forms are not adopted here.

For helpers online and for dealt masks, further proofs deal with [adaptive corruption by a guess and the strong form](../../../proofs/pingo-helpers-notions.md), quantum queries [on seeds](../../../proofs/pingo-helpers-quantum.md) and [on dealt masks](../../../proofs/pingo-dealt-quantum.md), and forgery in the presence of [several descriptions on one long-term seed](../../../proofs/pingo-helpers-committees.md). For helpers ahead, [a further proof](../../../proofs/pingo-helpers-ahead-as-specified.md) bounds forgery under classical queries, also with adaptive corruption by a guess and beside several descriptions on one long-term seed. It covers neither quantum queries nor the strong form.

### Forms

The crate builds the rows given in its specification. The proof's keys with a centre and Pingo's rows on its own key are absent from those rows, and test (G0) refuses a description that names them. Within a pool, blocks are all of one size. Because a pool on a triangle has only one active set, turns advance by pool.

### Size

The number of seeds that a party keeps is C(N - 1, g - 1). That is 6 at N = 5, 12,870 at N = 17, and 735,471 for 12 even teams among 25. A large team pushes g up, and among 25 the number can go as high as 2,704,156 seeds. No call limits this.

When helpers are online, pools and the signing stack are in line with pingo's figures in seven rows covering 5 to 17 signers, save for one change. For the key-generation stack, this is so in two rows with five holders (`tests/memory.rs`). The larger pools and the three rows above 11 signers go into one test that lasts minutes and runs only with `--ignored`. On the ramp with N = 11 and T' = 9 the kappa points get larger, and the fixed term of the bound on `Pool::stored`, which holds them, is 0.41 MB in place of 0.3 MB. The benchmark row store-pool includes both a ready pool and its supply of committed blocks.

Some blocks scale with the seeds, pieces, groups or sets of the key. If the allocator cannot provide such a block, a run, a round of the relay, `describe`, `load` and the key-deriving calls return `Own`. Such failures occur only under an address-space limit or strict overcommit (`tests/memory_keys.rs`). Other allocations lack a fallback: fixed-size blocks, short lists by party, and the lists that pingo keeps for a signer set, each smaller than 110 kB. A coordinator can push a shortfall onto them by way of the runs in flight, and such a shortfall terminates the process without wiping anything.

### Timing

`bash ct.sh glaze-helped` detects no secret-dependent branch, address or division across its runs. They take place on x86-64 and x86-64-v3, on a Gaussian ramp, on a stock triangle, and on teams with approvers outside (`examples/ct.rs`). In the last of them, a trusted dealer provides the key and the coins.

The refusals that the example plays after these runs give the same result:

- on tampered messages during key generation;
- on the ramp, on tampered messages at each step of a pool and of a block;
- on a foreign seed or approval;
- on a corrupted string;
- on a rest that does not pass the key check;
- where a false proof leaves the locks on the responses shut, so that no signature comes.

In a build with `lab`, run with `KEY=faults CT_FEATURES=lab`, no such dependence appears where a signer of each form refuses its own score. Nor does one appear, with helpers online or ahead, where a signer refuses its own masked values.

Overall, the check extends to honest runs and to the refusals above, and these take in only some of the refusals on the order and form of messages. Refusals on a failed draw or signature, the range tests of the key check, a pad with no room, and (M7) on dealt masks fall outside it as well. The check treats the values that the specification lists as open. This crate is subject to [pingo's limits on floating point and on timing leaks](../shared/README.md#limitations).

### Wiping

Wiping is done on a best-effort basis.

- A key boxes each of its turns, so that an empty turn contains no unset byte (`tests/wipe_keys.rs`).
- In each form, a pool wipes its block and series lists when it ends or is dropped (`tests/wiped_blocks.rs`). The unset bytes of these lists contain leftover stack bytes.
- A block places each pick in a box, so that the slot of a void attempt has no space for kappa c (`tests/wiped_picks.rs`).
- In each form, unset bytes also occur in the stage of a pool and in a proved block. They are in boxes that get wiped completely. The lists of sponges that derive a key are boxed and wiped in the same way, as are the steering tables in a key on dealt masks (`tests/freed.rs`).

In the blocks that keys and pools free, `tests/freed.rs` also finds no run of old stack bytes longer than 7. It is blind to what frames of the same call left behind, and it frees no group. No drop wipes the short runs of unset bytes outside these boxes and lists, which can also carry old stack bytes.

### Source structure

Because about two thirds of the online source mirrors pingo line for line, a fix in pingo must be ported to it by hand. `tests/copies.rs` fails once code changes in any of seven pingo files (coordinator, key, keygen, lib, names, nonce, session), and goes on failing until `tests/copies.txt` is updated. It does not show that the change was carried over, and it leaves the copies in `ahead` and `dealt` untracked. The main source has a few hooks for unit tests.

There are tests that look through freed memory for secrets. For each call a party makes on secrets, `tests/stack.rs` counts the bytes that call leaves on the stack, in all forms and at some refusals. A pool step leaves the tally under 256. `close` or a drop leaves it under 1 kB. When a value moves in or out, the tally is 1.5 kB or less, `load` excepted: the test it runs on the certificate reads public values beneath the wiped frames, and there the tally only has to stay below that of `verify`. The test counts these bytes and does not look at their contents. Two more tests demand that the stack read zero throughout, from 8 to 128 KiB deep, after Roots on dealt coins and after the key check (`tests/freed.rs`).

### Features

`dealer` and `lab` exist solely for testing, and this crate builds all its tests, examples and benchmarks with `dealer`.

- `dealer` provides keys and coins from a trusted dealer, and views of secrets. Its calls, `Store::dealt` among them, lie outside the form on dealt masks.
- `lab` offers cheats and dropped rules.

[A separate crate](../../experiments/helped-without-dealer) runs key generation and signing in each form with all features off, both with helpers ahead and with helpers online, and on the bytes of the vectors. On dealt masks it does the two runs among 25 holders on generated keys again, something that in this crate only an ignored test does (`bash check.sh long glaze-helped`). On seeds with five holders, it also flips one bit of each message sent to a party and runs a short campaign of altered messages ([`tests/refusals.rs`](../../experiments/helped-without-dealer/tests/refusals.rs)). Whenever this crate is part of a build, it enables pingo's feature `parts`.

### Sample calling program

The sample calling program is Unix test code, written for one party and one link. It omits:

- the transport and its authentication;
- agreement within the group on a kid;
- a clock for timeouts;
- swap, core files and memory limits.

The operator specifies the build. The program checks the owner and mode of its folder at start-up and at no other time. The folders above it are not checked, even though write access to any of them allows the folder to be swapped. Restoring the folder rolls back its counts and records.

## See also

- [Rows of glaze-dealt-check](../../../benchmarks/designs/glaze-dealt-check.md)
- [Rows of pingo-wider-check](../../../benchmarks/designs/pingo-wider-check.md)
- [Translation](../../../lean/ties/Rust/PingoHelped)
- [Refinement proofs](../../../lean/ties/Refine/PingoHelped)
