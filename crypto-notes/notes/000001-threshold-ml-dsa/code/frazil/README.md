# frazil

This crate implements Frazil according to the [specification](../../specs/frazil.md). The design is explained in [the idea page](../../ideas/test-hidden/frazil.md), and its security is proved in [the proof](../../proofs/frazil.md).

Under Frazil an honest majority can produce standard ML-DSA-65 signatures, which the unmodified FIPS 204 verifier accepts. Signing completes in three rounds after the message, or in two.

- Before the message, all holders run batches based on [pseudorandom secret sharing](../seed-engine/README.md). A batch draws the two parts of each nonce from small tables, secretly prepares *kits* for the single-scalar test, and opens the whole commitment.
- After the message, any T holders, or T fixed ones, name a *list* of *attempts*. An attempt pairs one nonce with one challenge. The signers open a late coin that fixes the challenges, and go on to release a *chain* of encrypted responses that ends at the first passing attempt.

## Options

Key generation offers three options.

- **Late approval.** With this option a list can start on an announced message and hold back its first responses, so that one round follows the approval ([Theorem 1](../../proofs/one-round-on-seeds.md#1-approval-at-the-last-message)). The option is rejected by the four rows on coverings and accepted by [the four rows](../../specs/moulin-on-coverings.md#2-profiles) on all sets that [fold on slots](../../specs/moulin-on-coverings.md#1-what-the-engine-adds). On these four rows [Theorem 1 (c) on coverings](../../proofs/frazil-coverings-as-specified.md#1-the-game-and-the-theorem) bounds forgery with the option, for classical queries and in the same notion: a forgery counts only on a message that is not signed late. [A test](tests/late.rs) signs with the option at 5 of 6 in both forms.
- **Sealed form** (feature `sealed`). This form tolerates copied processes and repeated draws within a budget, for example when a named set of signers has one member that is neither corrupt nor copied ([proof](../../proofs/resets-seeds.md#8-frazil)).
- **Levers** (feature `levers`). A key may name five optimisations, known in the specification as *levers*. They save a fifth to over two fifths of the bytes sent in three rounds ([proof](../../proofs/frazil-levers.md)).

## Coverings

Four rows, among 9 and among 25 holders, operate on a *covering*: a collection of sets of d holders, each set with its own seed, such that every set of f holders is contained in one of them. Shares on a covering are points of degree d > f. In two of these rows, T *fixed signers* sign, and the remaining holders are *helpers*, whose role is confined to batches. A second set-up on a *family* for these signers, and after it a *move* of the key, take the points down to degree f ([proof](../../proofs/seed-engine-coverings.md), [specification](../../specs/moulin-on-coverings.md)).

## Assumptions

At most f holders are corrupt, all corrupted from the outset, and the coordinator may lie. In the code, this f appears as `Profile::cheaters`. The field `Profile::f` records the degree, which is larger on a covering; for a tolerance of 8 corrupt holders it is 10.

The proof is a reduction to key-only forgery against standard ML-DSA-65, where t is given and the hash is modelled as a random oracle. For the rest of the protocol, KMACXOF256 and cSHAKE256 are modelled as random oracles, and ML-KEM-1024 is used for pairwise keys. If the set-up selects AES-256 for long streams, the proof also assumes AES-256 to be a pseudorandom permutation, including against short tests fixed in advance, where two rounds on up to 21 seeds call for an advantage of 2^-99 or less ([proof](../../proofs/frazil-streams.md)). On whitened streams, AES-256 is modelled as an ideal cipher.

The caller:

- creates each `Approval` itself, for one set of signers and one list, from the group of the share whose own report names the key, profile and holders it approves for (a group received from another party can be that of a different list), and hands it to `Party::sign` ([set-up](../../specs/seed-engine.md#7-set-up)). On revoking an approval, or when a list times out, it calls `Party::withdraw`;
- with late approval, admits each `Announcement` under a policy that it chooses and that keeps the waiting lists well under the limit of 64 open lists, and passes it to `Party::announce`. It reads the name of the list from `Party::waiting`. It calls `Party::approve`, one decision applying to one list, or `Party::decline` when it declines, when the wait times out or when it revokes the approval;
- with late approval, keeps for each waiting list at most one message whose Step was refused with Order, the newest. The ten bytes after the kind of its last entry are the [short name](../../specs/frazil.md#6-lists) of the coin that `Party::waiting` gives for the list, and the caller reads them itself. After the approval it passes this message in once more, without an approval. Such a Step is not a failure, so the coordinator's caller waits for the answers up to a timeout that it sets;
- limits its lists for any one message, as each approved list may yield one more signature on it;
- feeds fresh uniform bytes to salt, verdict, key generation and `Mover::new`, for one call apiece, and erases them after that call. Outside the sealed form, one party whose bytes for a salt repeat is enough to reveal the key to f corrupt holders (with no approval on slots among 3f + 1, or in key generation, where it fills a panel with them), and f + 1 such parties reveal it with no holder corrupt at all. A `Party` refuses only a repeat of the bytes of its newest salt;
- bounds the attempts it joins under one key to 2^65, over all restarts and all Parties of the key (`Party::used` counts them from when one Party starts), since the coordinator starts batches without an approval. It counts requests, set-ups, moves and runs of key generation with them;
- passes every other message in once. A message passed in twice spoils its list or batch;
- never copies or restores a `Party`, a `Keygen` or a `Mover`, since one restored party and f corrupt holders between them reveal the key (the sealed form tolerates some copies). It may keep a `Share` and `Keys` and build a new `Party`, which holds no items;
- stores `Share`, `Keys` and `Moved` in secret and authenticates them with the group under a key kept separately, as their digests catch a torn write but not a forgery. It uses them for one key only, and that key in no other form. No one else writes to the store, because a false store can be loaded, and blind writes combined with loads can read it, even under a tag;
- runs the set-up among the holders' authenticated ML-KEM keys and passes `Keygen` this list, taken from its own record. `Keygen` refuses dealt keys and any digest of the holders besides that of the list, so that, barring a collision, it also refuses a set-up of `Setup::firm`. The caller also:
  - gives `Host` and `Coordinator` the same Terms as the holders;
  - stops at a cap on `Keygen` runs over all set-ups of the list, restarts and processes, and raises the count in its store before it starts one;
  - takes the public key from its own share after all holders have sent one `Share::report` on authenticated links;
  - files approvals by kid;
- starts a `Keygen` only on `Keys` that have been durably written, read back and tested, reports only on a share that has been durably written, read back and tested (`Share::decode`, `Share::fits`), files shares by kid, and drops any `Keygen` that times out. It never erases or overwrites a share it has stored or the `Keys` it was made on, except on its operator's word to retire, which names each stored share and erases shares, `Keys`, moves, second `Keys`, copies and open processes in one act ([specification](../../specs/frazil.md#3-key-generation));
- takes no key from reports after a host of the list has retired or erased its ML-KEM key, gives a word to retire only once each taker's record says so, and uses a key for reports beside one ML-KEM key only ([set-up](../../specs/seed-engine.md#7-set-up));
- treats the group from `Host::group` as a claim until all N reports name its kid and tr. `Host::group` returns when the relay has ended, even if no holder has passed, and in [a test](../experiments/attacks-frazil/tests/reports.rs) the network alone handed the host a key of its own. The caller uses the group only if each of the N reports names the kid and tr of this group, with the profile, holders and origins in the caller's own record;
- takes families only from the `families` module, selects the fixed signers outside the protocol, and calls `Setup::on`, `Keygen`, `Setup::beside`, `Mover` and `Party::for_signers` in this order;
- files each move that it has passed by kid and names, with its second `Keys`, replacing none. It builds a `Party` on the move that the coordinator names (`fixed::Host::names` is only a claim), and passes a helper no commitments, which the helper refuses;
- caps the requests it joins on one set-up at 2^64 on AES streams, plain or whitened (since in three rounds, batches of kits alone need no approval and count no attempt), and on whitened streams tests the form in fresh reports on the set-up from all holders ([proof](../../proofs/frazil-streams.md#7-what-the-rules-are-for));
- for a sealed key, satisfies [the requirements of the sealed engine](../seed-engine/README.md#assumptions), and specifically:
  - creates one `sealed::Process` at each start and reads all `Keys` via it;
  - calls `Setup::sealed`, `Keygen::sealed` and `sealed::load` instead of the plain calls;
  - lets bytes for salts repeat in one process only. A restart on repeated bytes amounts to a copy under each name, so these bytes should include a clock or counter that no restore rolls back, and a counter is raised on disk before the draw that reads it;
  - stores no share under a kid that the process holds or has held;
  - keeps one count of attempts and one of `Keygen` runs, shared across all processes of the holder, which no restore rolls back;
  - with named signers, chooses the sets outside the protocol, passes them to `Party::admit`, runs one `Coordinator::for_named` for each set and passes commitments to that set's signers only;
- calls `Party::abandon` (until then `Party::salt` refuses and takes no owed entry) and `Coordinator::fail` if a batch times out or a holder does not pass, and `Coordinator::abandon` if a list fails. It calls `discard` on both when the two stop agreeing on what is held.

## Running

```sh
cargo run --release -p frazil --example demo
cargo test -p frazil
cargo test -p frazil --features lab
cargo test -p frazil --features parts --test long_spans -- --include-ignored
HOSTILE_SECONDS=1800 cargo test -p frazil --test hostile -- --ignored --nocapture
cargo bench -p frazil --bench rows -- quick
cargo bench -p frazil --bench rows -- 17-of-25 degree=10
cargo bench -p frazil --bench rows -- 3-of-4 approval=late
cargo run --release -p frazil --example sealed
cargo bench -p frazil --bench rows -- 3-of-4 guards=named
cargo run --release -p frazil --example levers
cargo bench -p frazil --bench rows -- 3-of-4 levers=all index=first
cargo run --release -p frazil --features parts --example gaps -- 13-of-19
```

The benchmark measures the steady state over complete batches, for a single set of signers. For several sets of signers, the example gaps times what one signer expands after the message on Keccak streams. `bash check.sh reference frazil-tables frazil-deeper` regenerates the tables with the scripts in vectors and compares them with the source; `frazil-chains` checks the chains of the noise against calc.

## Features

By default the crate enables `instruction` (the processor's carry-less multiplication instruction), `sealed` and `levers`. check.sh also tests the crate without `sealed` and `levers`.

The other features expose parts of the crate to tests and to the crates that depend on it.

- `lab` lets tests omit rules. It also adds hooks for corrupt parties, a dealer, and a trusted party that replaces batches. That party draws its nonces and coins over the integers, from the alias tables of a batch. The demo, the benchmark, ct.sh, the vectors and the campaigns also run the library without `lab`.
- `inner` exposes parts of the crate to [the robust form](../frazil-robust/README.md). Every build contains the rows of the robust form but rejects their keys at `Party`, `Coordinator` and `Keygen::new` ([tests/robust.rs](tests/robust.rs)).
- `parts`, which `inner` enables, exposes the points of a share, programs, samplers and `Keygen::named`. The name given to `Keygen::named` must hash profile and terms under a dedicated label and must not be the kid of a key. `Keygen::named` does not test the digest of the holders. The dependent crate must test that this digest is `setup::holders` of its list, since the call also takes a set-up of `Setup::firm`. These calls exist for the dependent crates, which keep the single-use records themselves.
- `whitened` admits plain set-ups on [whitened streams](../../specs/frazil.md#13-option-whitened-streams) but not sealed ones. At 13 of 19, a batch with its signatures took about a seventh more work on whitened streams than on plain AES in three rounds, and nearly a third more in two (measured, [rows](../../benchmarks/designs/frazil.md), a single run per form, compared across entire batches).

The robust form, frazil-large and outside-tables enable both `inner` and `parts` for all users in one build.

Some calls do not check their profile or share.

- `Layout::new` and `Keygen::named` reject a profile outside the table or of the robust form. `Batch::start` is public only under `lab`.
- `batch::Builder`, `commit` and `draw` accept the profile without checking it.
- In every build, the calls on `Profile` and `Order`, `coordinator::response` and the calls of `families` and `view` can panic on an invalid profile.

## Map from specification to code

| Step of the specification | Code |
|-|-|
| Pieces and residues modulo P (section 1) | seed_engine::{pieces, large}, sources |
| Profiles and shares (section 2) | profile, key |
| Key generation (section 3) | keygen::{Keygen, Host} |
| A batch (section 4) | tables, draw, batch, items |
| Commit (section 5) | commit, Party::{verdict, take}, Coordinator::committed |
| Lists (section 6) | Party::sign, list, view, Coordinator::{begin, round, resume} |
| Two rounds (section 7) | garble, small |
| Rules on items (section 8) | stock, Party::{salt, join, sign, withdraw, discard} |
| [Coverings](../../specs/moulin-on-coverings.md) | seed_engine::family, families, fixed::{Mover, Moved, Host}, Party::for_signers, Coordinator::for_signers |
| Late approval (section 10) | Profile::with_late_approval, Announcement, Party::{announce, waiting, approve, decline}, List::holds_back |
| The sealed form (section 11) | sealed, Profile::with_guards, Keygen::sealed, Party::admit, Coordinator::for_named, List::{add_tags, start_chain} |
| Five levers (section 12) | levers, Profile::with_levers, Coordinator::index_first, the modules levers under tables, batch, commit, list, party and coordinator |
| Whitened streams (section 13) | draw::whitened, seed_engine::pieces::Pieces::hashed |

## Verification

In Lean, refinement proofs establish that the translated code computes a Lean form of the specification ([theorems](../../lean/ties/Refine/Frazil), [translation](../../lean/ties/Rust/Frazil), [guide](../../lean/GUIDE.md)).

The proofs apply to the build with the default features `levers` and `sealed`, using the software implementation of carry-less multiplication ([translate.toml](translate.toml)). The features `inner` and `parts` make further calls public.

The coverage is not the same on every row.

- For the seventeen rows where any T holders sign, the theorems cover the individual calls under all the options that row accepts. For rows of the robust form, key generation is covered too.
- The two rows with fixed signers have theorems for the move, the draws, the circuits of tables, Commit, lists at a signer, the coordinator and the calls of a signer. There are none for the program and the rounds of batches, the rounds of key generation at a holder, or the helpers' later calls.
- On the six other further rows, the theorems reach the calls on batches and key generation only on what the engine returns.
- For the eight further rows, the ones in [the specification on coverings](../../specs/moulin-on-coverings.md), it is not shown that any state is reached, and no theorem establishes that the calls on batches, on key generation or of the move return. [A test](tests/laws.rs) replays batches and moves on these rows with changed messages ([log](runs/laws-long.txt)).

| Theorem | What it covers |
|---|---|
| Main.stored, sourced | profiles of all rows and options, requests with named signers, groups, shares and reports on all bytes, and all points that a holder draws from its seeds, on all sets or on a family |
| Main.prepared, generates | circuits (at the builder, under a cap on the size of the program, with values in the clear that no claim joins to a run), shared coins and adders, the programs of a batch and of key generation, and the work between their rounds, on what the engine returns |
| Main.moving | stored moves on all bytes, the tests of parties and coordinators for fixed signers, the first state of a signer on seeded keys, and the program, holder and coordinator of a move, on what the engine returns; the premises of its claims on a move have no witness in Lean, and the compiled run tests those on the shapes of layout, masks and replies on the vectors |
| Main.committing, listing | Commit, the tables and the walk of two rounds, Pick, List and Step on all replies, with sealed seeds, tags, cut terms and rests |
| Main.holders, coordinators | the public calls with reply, refusal and new state; a given signature passes Verify |
| Main.returning | under the eleven rows on all sets with no check on slots and each option: from new on, the engine takes these programs, the premises on the shapes of its results hold, and all calls that change a state return on all bytes if streams hold enough good strings and counts stay under the caps; no pass is shown |
| Main.rules, fitting, reading | on the Lean form: spent items stay spent in one memory, eight bytes name at most one batch that a holder holds (not shown for open lists or the coordinator), named batches serve their signers alone, holders read what the coordinator writes, and under the eleven rows with no guard and no lever pads cancel and sums give the shared values |
| Main.listing, holders, rules (option) | announce, approve, decline and waiting on all bytes; on the Lean form, a list that waits has sent no body and answers a Step with masked numbers alone, and only an approval of its d_1, signers and mu ends the wait |
| Main.optional | on the Lean form, as single steps: pads cancel and tags match on one view if the terms without tags add up to the signer's own key (shown on no sealed row), first parts and rests open, cut terms add up within their error, and levered nonces have their values on true lifts |
| Main.linked, keying, running | where the calls return, rounds chain and a share follows the key test; on the Lean form, under the eleven rows with no guard and no lever, true values give a key that passes its test, and signers and coordinator keep one view of a list |
| Main.modelled, canHold | levels (off the robust rows), tables, coin, roundings, chains (also off half integers), Pick, the response (in three rounds) and trits are those of the proof's model as single formulas; no bound is carried; and the premises on states can be met (past the reply to Join only on runs of the engine written by hand), while most premises on honest runs have no witness |

Premises of the proofs:

- words of 64 bits, and counts that stay below their caps;
- for the claims that calls return, streams with enough good strings, a property that is not proved for the hashes: for the engine, whose pads are read within a stream's first 2^56 bytes, every stream is assumed to contain a good string within 1,024 bytes of each position below 2^56; for Commit and lists, a good string after each position. If a draw (for instance the view's shift or the modulus draw) finds no good string, the claims made under these premises say nothing ([bounds on streams](../../lean/BOUNDS.md#s17), [draws](../../lean/BOUNDS.md#s49), [pads](../../lean/BOUNDS.md#s48), [engine draws](../../lean/BOUNDS.md#s57), [draws in this crate](../../lean/BOUNDS.md#s51));
- ML-DSA at the loop bounds of the crate mldsa: Pick and Verify read each challenge from the first 256 bytes of its stream, in the code and in the Lean form ([bound](../../lean/BOUNDS.md#s4));
- AES treated as an external call, and an alignment call that returns;
- for the rules by name, fresh last digests. Only on the batches it holds does a holder check these: it drops a batch at one Spend of the whole batch, at discard, as soon as all its items are spent, and at Commit if the batch names other signers.

Tests, rather than proofs, back the sizes of the families and the digests of the two coverings. The eight further rows have as their sole witnesses three rows (one on all sets that folds on slots, one on a covering and one with fixed signers) and seeded keys on the terms of a row with fixed signers.

The theorems claim no security game, no pass of a batch and no honest signature, state none of the values that the engine keeps and opens on these programs, and say nothing about copies of a holder, what a seal or tag hides, or how the deeper tables are distributed.

From key generation to signatures, [a compiled run of the translation](../../lean/ties/test/frazil-run.sh) matches vectors/runs.txt, late.txt, sealed.txt, levers.txt and coverings.txt. In every round the run tests the premises about the shapes of what the engine returns, including the move's, and none about shared values. Under fixed signers, its check on batches covers only the shapes of what a signer holds at the pass.

Outside the proofs:

- any build that omits `levers` or `sealed`;
- the features `lab` and `whitened`;
- four calls read only by dependent crates, about which nothing is claimed here: `Keygen::named`, `Host::named` and `Share::points`, which `parts` brings in and no theorem covers, and `Builder::lifted`;
- clmul done by the instruction;
- Keccak on eight lanes;
- allocation, timing and wiping.

The trusted base consists of the compiler, Charon, Aeneas, Lean, the models of the standard library and the use inside other calls of the model of the sponge of [moulin-core](../moulin/core/README.md), whose proofs link that model to its Keccak call by call.

Each source mutation listed in [mutants.tsv](mutants.tsv) causes a proof to fail.

## Tests

Each test of a refusal has a counterpart that is accepted. If a test omits a rule and the key or a secret leaks, that attack justifies the rule.

### Real batches

The tests cover the following up to 7 of 10 (9 of 13 for keys):

- key generation, tested at both edges;
- nonces and kits, compared with their values computed in the clear;
- the premises about values of the theorems on honest holders, with no seal or lever: sharings and true values in key generation, sharings and true squares under lifted values, and shared verdict bits ([tests/values.rs](tests/values.rs));
- false replies and terms;
- the counts of bits and rounds;
- signing in both forms under three standard verifiers;
- vectors.

### In the clear

These tests check the masses of the tables and the coin, the circuits for every row and cell, the verdict bits, the walk and every division.

### Long spans

Under the feature `lab`, sums are reduced after two sets rather than 16,384, and the masks of key generation after eight rather than 4,096. This is why tests/long_spans.rs runs under the feature `parts` and rejects `lab`. At 13 of 19 it finishes in seconds. With --include-ignored it also runs at 17 of 25, which takes 45 minutes of processor time and 2.5 GB.

- In three rounds, each item below equals its sum over all 27,132 or 1,081,575 sets, computed on exact integers, and differs from the sum that omits one set. The items are r and its second form, the masks of kits and their scaled forms, mu, and the values signing expands.
- At 13 of 19 these sums stay within their words with no reduction inside a pass. Removing any one reduction makes a short test fail. For batches this is a unit test on the largest words over 17 spans. For signing it is 490,314 sets at 17 of 23, and for key generation 75,582 sets at 17 of 19.
- tests/long_spans.rs also compares both forms, the values with coins and the masks of key generation with exact sums. It further shows that a move has fewer than 16,384 seeds and hence fills no span.

### The trusted party of lab

These tests put the trusted party of `lab` in place of batches and keep Commit, the tables and the lists real. They cover:

- the test's pass rates, the widths of the noise, and row 2 at 13 of 19;
- refusals, together with the state that follows each;
- the length of the key within the test of a showing;
- every attack in the proof's attack table, each of which succeeds once its rule is removed.

The attack-table rows that concern values (the lean with no test, and effects on the pass rate) are computed on [the model in calc](../calc/variants/moulin_tables_toy.py) rather than on the crate. The feature `lab` cannot omit the pad of Mask, so the test of this rule takes the pad off the terms itself.

### The option of late approval

[The tests](tests/late.rs) run each rule of the option beside a counterpart that omits it, at Steps with and without a Mask. They also cover unchanged messages, refusals, declined lists, vectors and signing on real batches up to 5 of 7. Signing runs, campaigns and ct.sh pass the Step in before the approval and again after it. The tests catch each change to the option in [tests/mutants.tsv](tests/mutants.tsv) (`python3 tools/test-mutants.py frazil`).

### Lying coordinator

A simulated coordinator lies. It sends random lists, steps, showings and replays as the set of signers changes, and approvals arrive early, late or never and get revoked. Throughout, no attempt is opened under two challenges and no body is sent unless approved.

### Campaigns

The campaigns vary messages and stop after 20 seconds unless HOSTILE_SECONDS is set. In 20 seconds most of them reach only a small part of their cases, and those on real batches among nine leave most messages unchanged. [A stored run](runs/hostile.txt) goes through all cases of the campaigns except the ignored one and those on fixed signers, on sealed keys for signing and on batches with levers. In longer runs, the campaigns on real batches for fixed signers among nine still exercise only a small part of their cases, which changes each message at least once. Campaigns at 7 of 9 are listed below, under the covering among nine.

### Constant time

On x86-64 and x86-64-v3, ct.sh finds no secret-dependent branch, index or division. It checks key generation, both circuits, both forms, late approval and a false showing at the following sizes:

- 3 of 3 and 3 of 4;
- 5 of 7 in three rounds on short circuits;
- 5 of 9 with a second set-up, a move and their stored forms.

Once a two-round batch at 3 of 4 is over, the blocks that a dropped party freed hold no word of the keys of its attempts. If a party boxes the first attempt of a batch at 3 of 4, the 2 KiB of stack below contain only zeros in both forms (tested on Linux). This does not hold in three rounds without the wipe in `commit::send`, or in two rounds without the wipe in `garbled`.

### The covering among nine

- Both forms sign with no dealer, and the nonces and kits equal their values computed in the clear.
- False replies are rejected in batches of both rows, in key generation at 7 of 9, and in a move. The first two cases are paired with accepted counterparts. In batches, neither side includes the hashes of parts.
- Campaigns run on both rows. At 7 of 9 they cover set-up, key generation, lists on the trusted party and real batches. The campaign on real batches is an ignored test that checks only a small fraction of the cases.
- When the set-up and key are dealt, the code rejects torn moves, moves that do not name T holders, other keys whenever a move is called, and other sets of signers.
- Six rules each have a counterpart test that, with the rule taken out, reveals the key, a sum of a rejected response or a failed run. These rules concern the body, senders and family of a move, the degree of a dealt key, the family of mu, and the form of the signers.
- Up to 7 of 10, the tests sign on real batches. Signing in larger cells happens only in the benchmark.
- Each of [the listed changes to the code on coverings and options](tests/mutants.tsv) is caught.

### The sealed form

- The tests span rejected profiles, keys, requests and lists, the sealed rounds, signing up to 7 of 10, vectors, campaigns, the lying coordinator, and ct.sh (CT_EXAMPLE=sealed CT_FEATURES=sealed).
- Attacks with copied processes run against generated keys for 3 to 7 holders. Each of them runs with one rule missing and also with all rules in place. The attacks on lists are repeated with late approval, at 3 and 4 holders.
- These attacks recover the key if any one rule is missing, be it tags on the keys of the coin, seals on slots, seals in key generation or named signers.
- Without seed derivation, the attacks learn a quarter of the noise.
- On one slot, either with no guards or on pads that read no view, the attacks uncover the masks of kits. After another 18 runs they also uncover a nonce through Open of the check. For five holders, this test is run only with --include-ignored.
- Even with all rules in place, the attack on a second set gets the key when all of 3f + 1 guard, in keeping with the sealed form's budget under Limits.
- On a constant source a plain Party refuses its second salt, but the key leaks if other bytes come in between, and in key generation. A sealed process draws a new salt at each call on such a source and refuses the recorded request, also after other bytes and in key generation.
- Another test shows that a list declined by one process still signs if a copy of that process is handed an approval.

### Levers

- Tests check rejected profiles and keys, the deeper tables and both new circuits in the clear, and the nonces of real batches against their values.
- Their scope extends to counts of bits and rounds, false replies, widths under cut terms, signing up to 7 of 10, vectors, campaigns, and ct.sh (CT_FEATURES=levers).
- Counterpart tests show that:
  - a coin or a picking bit shared among several places ties those places together;
  - a sign lifted on one bit fewer falls outside the table;
  - a piece that is one bit short reveals the sign with probability 0.58;
  - a rest lying outside the chain yields the key in two moves.
- There is no such test for the rule on the ring that holds the pieces, as a nonce appears in left factors only.

### Whitened streams

The tests cover the coins of scaled pieces, spares included, comparing them with the specification text. Beyond these, they cover the largest batches, signing up to 7 of 10 with no option and at 3 of 4 with late approval and with levers, vectors, and ct.sh (CT_FEATURES=whitened).

### Second derivations

Commit, the key parts, the digest of a step, the pads for three uses, a move, and the masks of verdict bits are also recomputed from the specification text.

## Limits

### Exposure of the key

All of t is public. Pooling any f + 1 stores recovers the key. With a covering, that means any f + 1 contained in no member. After the first round of a move, whether that round passed or not, it means any f + 1 contained in no member of the second family, and so any f + 1 of its signers, for as long as first `Keys`, second `Keys` or stored moves last. Seeds are long-lived, and old nonces can be rebuilt from them. In [a test](../experiments/attacks-frazil/tests/duties.rs), the key was recovered from one recorded release and the seeds of f + 1 holders, but not from the seeds of f. A wrong family reveals the key. Any new set-up must also replace and erase the ML-KEM keys.

### The sealed form's budget

On a name with c corrupt parties and e copied ones, the sealed form calls for c + e < N in key generation, and in batches for c + e < T among named signers, or c + e < 2T - N if all guard. These conditions must hold permanently. A restart on repeated bytes also qualifies as a copy.

- If 2f + 1 named signers sign, or all of 2f + 1 holders do, the sealed form withstands f copies alongside f corrupt holders. In the setting where any 2f + 1 of 3f + 1 sign, the key falls to even one copy plus f corrupt holders, by way of a second set of signers.
- The store determines noise and tables, so reading it later shows them for all past batches. If all signers run twice from a mid-batch snapshot, anyone can recover the key from [6 to 14 pairs of signatures](../experiments/attacks-frazil/tests/lists.rs), and the coordinator can recover it from one pair.
- For any set of named signers that some process has ever admitted, at least one honest member must never be copied. No two sets share a supply, though all of them draw on the same 64 batches of a party.
- No value of `Keys` draws more than 2^32 - 1 salts. Coverings cannot be combined with the sealed form, and neither can the rows that fold on slots. Under late approval, an answer from `Party::decline` is valid only in the process that gave it.

### All parties must answer

In a batch, all holders answer each round (64 rounds absent folds and about 73 with them, or 17 and about 26 on short circuits). In a list, all signers answer each round. An abort does not single out a culprit, and a test that is refused cannot be told from a lie.

### Records in memory

A signer keeps its records of spent items in memory, which is why a restart spends all items. A party refuses a batch whose last digest starts with the same eight bytes as that of a batch it holds. It knows nothing of batches that it has dropped or, as a helper, never held, and so the plain form counts on fresh bytes for each salt. No party ever runs two batches concurrently. The coordinator sets the batch size within the specification's caps of 128 attempts and 512 kits (24 minutes of work or more at 17 of 25 with no covering, scaled from [a batch of 36](../../benchmarks/designs/frazil.md#t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-aes-keygen-run)). The key does not survive the permanent loss of one holder or of one store of `Keys`.

### Late approval

A key with late approval loses an extra 1.28 bits of the forgery bound, even when it never takes an announcement ([Theorem 1](../../proofs/one-round-on-seeds.md#1-approval-at-the-last-message)). The proof for second committees [carries to such keys](../../proofs/second-committees-frazil.md#7-late-approval) at the same loss. Here signing is a weaker notion. A message is taken as signed when all honest signers of a list have sent their first bodies on one view. A party's approval is consumed permanently as soon as the party has sent its first bodies. Those bodies open when the other signers answer, and so the approvals behind a signature do not have to hold at a common time. A list that never receives approval spends every one of its items, and all T signers must still answer. This coordinator keeps one announcement waiting at a time, and the next `Coordinator::begin` spends it.

### Key generation

During key generation the key is opened under 26-bit masks, and rho and t are made public before key generation's check. A corrupt holder can consequently abort runs it dislikes. Both are accounted for in the proof.

### Aborts

After seeing the coin or a response, a coordinator or signer is able to stop. By doing so it can make honest parties spend items, and one signature that was revealed can be kept back.

### Shared coins and levers

A batch using shared coins lasts 85 rounds, or about 94 with folds, and a short batch needs one round more. Adders add seven. The bound loses [as much as 0.04 bit more](../../proofs/frazil-levers.md#6-the-theorem-with-the-levers). Levers are incompatible with late approval, the sealed form, the robust form, coverings and the rows that fold on slots. Sending the index first adds one round to a list, and if an answer to Respond is spoiled or lost, a new list is needed. The tests run real batches with levers up to 7 of 10, and the benchmark goes as high as 13 of 19.

### The cost of Keccak

The proof assumes KMAC, and when Keccak produces the streams no assumption on AES is required ([proof](../../proofs/frazil-streams.md)). At 13 of 19 in three rounds, a batch together with its signatures needed eight times the work on Keccak streams, and after the message each signature took a signer 0.66 s instead of 0.07 s (on a processor with 512-bit VAES and four-lane Keccak; [rows](../../benchmarks/designs/frazil.md)). At 17 of 25 one batch on Keccak took 8.4 times the work ([scaled](../calc/variants/frazil_work.py)), and half a minute after the message. The figures refer to the benchmark's signers, who are the first T holders. [Counting permutations](../calc/variants/frazil_signer_sets.py), an average set of signers works about three times as long after the message. The worst set works five times as long at 13 of 19 and six times as long at 17 of 25. At 17 of 25 these come to about a minute and a half for the average set and over two and a half minutes for the worst.

### Seeds

A holder keeps one seed for every set of f other holders (735,471 at 17 of 25) and expands them all in each batch, List and Release. For Keccak streams, a set of signers with gaps works as much as six times as long after the message as the first T holders. For the covering among 25, a holder stores 23,529 or 27,324. Each set of fixed signers adds up to 12,881 at a signer and 6,148 at a helper, with a `Party` for each.

### Lists

After a pass a list stays open until its showing arrives, so `Party::withdraw` can spend as many as 15 good attempts on each list, and the next list is then refused together with all its items. In [a test](../experiments/attacks-frazil/tests/duties.rs), 13 to 15 attempts were left by a showing and none by a timeout, and the next List was refused. A Close entry passed to `Party::sign` ends a single list, the oldest whose coin fits the short name, and the call does not say whether it found one. The crate builds the forms of its two specifications, in which all holders prepare, the coordinator runs lists one at a time, and neither repair nor refresh is offered.

### Claims that calls return

The claims in Lean that calls return suppose that the streams hold enough good strings. A random oracle does not satisfy this premise for the engine's rounds, and so these claims do not establish that a run on real hashes returns.

### Timing and wiping

Wiping is done on a best-effort basis. From timing one can learn which strings a sampler rejected and which public test ended a list. The classical forgery bounds are unaffected by what timing shows about the samplers ([on Keccak](../../proofs/frazil-as-specified.md#8-known-bytes), [on AES](../../proofs/frazil-streams.md#6-adaptive-corruption)).
