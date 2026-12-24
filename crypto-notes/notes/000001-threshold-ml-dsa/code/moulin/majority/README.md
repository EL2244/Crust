# Majority Moulin

This crate provides majority Moulin. In it, T of N parties (3 ≤ T ≤ N ≤ 128) produce one ML-DSA-65 signature in standard form, one that an off-the-shelf FIPS 204 verifier accepts. Signing has six online rounds. In batches and signing, an honest coordinator usually identifies a cheater or a pair that includes one. If there are spare parties, a packed form brings the cost down.

The key follows the distribution of FIPS 204, except that about 4% of honest runs of [key generation](../../../specs/moulin-majority.md#6-key-generation) fail its tests on the key and start again. It is Shamir-shared with degree f = ⌊(T − 1)/2⌋. While the message is still unknown, the parties run a multiparty computation to prepare batches of nonces and rejection coins. The online rounds consume these batches. With the packed form, several values go into each polynomial of a batch. For details, see [the page](../../../ideas/test-hidden/moulin-majority.md), the specifications for the [plain](../../../specs/moulin-majority.md) and [packed](../../../specs/moulin-packed.md) forms, and the [proofs](../../../proofs/moulin-majority.md).

The code tracks the specification section by section. It covers the sealed layer of section 15, a protection against repeated sources and copied processes. The crate for helped Moulin builds on it. For the calls that the refinement proof covers, the caller is responsible for approvals, the mark of section 11, and storage. The `host` module handles some of this.

## Running

```
cargo run --release -p moulin-majority --example demo
cargo test --release -p moulin-majority
cargo bench -p moulin-majority --bench rows [-- quick] [unsealed]
cargo bench -p moulin-majority --bench rows -- group=cheaters
cargo run --release -p moulin-majority --example counts -- plain 3 5 3000 256 50
bash ct.sh moulin-majority
```

Setting FULL=1 makes the tests run long sweeps as well. Both the demo and the benchmark have the sealed layer on. The argument `group=cheaters` produces the rows beside cheaters, while the example `counts` prints the public values of honest runs for [a statistical test](../../calc/security/statistics-crates.py). `bash check.sh reference majority-messages` checks the crate against [a second program](reference/check.py), which requires Go 1.27. Except for empty messages, that program sends what this crate sends with the layer off. The other parts are checked by the same command with `majority-messages-sealed`, `-runs`, `-sealed`, `-refusals`, `-ends` or `-key-file`. The row `moulin-counts` compares the bytes in `tests/costs.rs` with a closed count ([counts.py](reference/counts.py)). The feature `lab` exists for tests only. It adds `host::Keys::given`, which builds a record from given seeds, and `keygen::KeyGen::on_keys`, which starts key generation at round 2 with given keys.

## Structure

The coordinator performs public steps only, reusing the parties' code, and never holds a share. Names in the code are shorter than those in the specification.

| Code | Specification |
|-|-|
| session | run |
| place | rank in a run |
| olds | the set S |
| holders | signers |
| plain and kept values | working and output values |
| plain batch | unpacked batch |
| candidate | rounding pair, or a mask that may be out of range |
| cover | full-degree mask |
| K and Kq | the fields of the check |
| word and strings | the coordinator's fields and salts |
| locked | the echo committed |

This is where each part of the specification lives in the code.

| Part of the specification | Code |
|-|-|
| 1, committee, stored share, task | committee, group |
| 2, rounds, keys, pads, tags, Form, Own, Auth | wire, channel, pairs |
| 2, Fit, OpenShort, OpenLong | open |
| 3, Deal, Reveal, Mul, Keep, signs, comparisons | deal, relations, engine, coins |
| 4, the check | engine::Engine::check, fold, extension |
| 5, the commit point | prepare::Prepare::round, disclose |
| 6, key generation | keygen::KeyGen, key |
| 6, 8 and 11, stores, marks and approvals at a host | host |
| 7, a batch, rounding and audit | prepare::Prepare, plain, rounding; coordinator::Preparing |
| 8, the online phase | sign::Batch::sign, sign::Signing; coordinator::Online |
| 9, identification | coordinator::take, Preparing::identify, decode::judge |
| 10, the next set | select::Selector |
| 11, resharing | reshare::Reshare; coordinator::Keying |
| 6 and 11, report and key file | key_file |
| 15, the sealed layer | sealed::{KeyGen, Reshare, Prepare} (parties), sealed::{Keying, Preparing, handed} (coordinator) |
| Packed form | packed::Packed (parties), packed::Desk, Selector::widen (coordinator) |

The crate also has two engines, cheater tracing, and the hooks that the crates built on it use. These hooks set `committee::Form` and call `Task::sized`, `Batch::spend` and `start_on`. This crate uses none of `Channel::mask`, `Task::extra`, the kind of a phase, or the `more`, `extra` and `held` fields of `KeyGen`.

## Duties of the caller

The crate assumes that, besides the coordinator, at most f parties of a committee are corrupt. The caller of each party must fulfil the duties below, which are explained in sections 1, 6, 11 and 12 of the specification. The rows of [Tables A to C](../../../proofs/moulin-majority.md#11-inputs-of-the-steps-around-the-code) bind as well.

- Obtain each committee, and the public part of each sharing that the party joins, through a trusted channel.
  - The crate has no transport. Sign words and frames as [rules H1 and H2](../../../proofs/moulin-majority-hosts.md#1-the-game-with-hosts) require, with a stateless scheme that bears supplied coins and one durable sequence of numbers per opening of a channel.
  - For reads of a machine to expire with its committee, follow [rule H7](../../../proofs/moulin-majority-hosts.md#7-mobile-corruption). At the machine, compare by hand the hash of every new ML-KEM key, with the opening and number of the word to draw, and tr after a key generation. Keep the signing keys, ledgers and numbers of operators and applications off the machine. A machine that was controlled must be set up again by hand on an empty store.
- Pass the string M′ of FIPS 204, with its frame, to `Batch::sign`, and committees to `KeyGen::start`, `Reshare::give` and `Reshare::take`, only after you have approved them.
  - An approval of a message or of a move names the stored sharing. Record that sharing at the start, as a `Batch` does not expose it.
  - When approving, the operator reads this name from the share the party holds, verifies it against the trusted description and tr, and stores it together with the approval.
  - An approval names its role (old or new party in a move) and is valid for one run in that role. A retry needs a new approval. On a machine that belongs to both committees, keep each role's approvals separate.
  - If an approval is withdrawn or expires, drop each `Signing` on that message.
- Start phases only through `Batch::sign` and `key_file::sign`; no call that starts a phase accepts μ. The public calls `sign::challenge` and `sign::signature` take μ from their caller, so keep them from all other use and take no μ from outside. Only the crates above may use `key_file::spend`, as it takes whatever message it is given, including a foreign key file. An approval reads the form of M′ and refuses a weak pre-hash.
- For each committee, draw a new ML-KEM key and a new hedge, and store with them a record of the key and the order number.
  - The first bytes come from a sound and secret draw, under the sealed layer as well, and do not depend on any later state of the source or on any state that was read or set before (section 12).
  - Write the record whole or not at all.
  - Store the layer, periods and lifetimes in the same write and never alter them, as no call stores this setting.
  - Target a committee with key generation or with resharings of one key, but never with both.
  - The committee's context includes its order number. Move a key only to a higher number.
- After confirm has passed, store a mark on that sharing under its name. Sign a key file only when this mark exists, and only on the old name recorded in your approval.
  - Retire committees by their order number and never by the old name in a file.
  - As `key_file::read` accepts a file for any key, compare that key with yours. For a valid key file that matches your key, store the file and retire each committee of lower order.
  - Write the new key file next to the one already held, and delete the old one only after the new one is durable (rule S1). A held file bars this key in committees of lower order, even when it fails to load.
  - Retiring a committee means ending all its approvals, sessions and batches and clearing from memory what these and earlier sessions held, then erasing the ML-KEM key and hedge, then the share, then the record, each durably before the next and all after the key file is durable.
  - Repeat this at each start. Until then, old shares and batches remain able to sign.
  - When the new parties outnumber the new threshold, a coordinator together with one faulty new party can, once the old shares are gone, leave a committee that signs but never moves the key. One false order number near the top can do the same if the operators of N - T + 1 serving parties accept it. A group meant to move its key again keeps to [the rules on who keeps the file and on numbers](../../../specs/moulin-majority.md#keeping-a-key-movable), under which a file is stored only when the operator says so. None of the calls checks these rules.
- A share may be written only while the ML-KEM key is on disk, and only after a durable entry has named all the space that the write will use. An entry without a complete share counts as a damaged share (rule S0). Each test must be atomic with the write or erasure it guards. A failed read is treated as a standing share. Abandoning a resharing never justifies erasing a share. On giving up a target, end its runs and approvals, name the key drawn for it, and, if no share stands and the key is bound to this target or to none, erase the key along with its hedge, erasing the record last (rule S2). Section 11 gives the full rules.
- Run sessions through the `sealed` module.
  - Give each role in each session a fresh seed, the long-term secret (the hedge) and the period of your clock.
  - Under this arrangement, repeated seeds and processes copied between steps are tolerated as long as each session contains a party that is not corrupt, whose nonce no second run ever has, and of whose state in the session no second process ever holds any part other than the stored share. Within a batch, that party must be a signer.
  - Never run the unsealed calls on a share that sealed sessions use, because one repeat there reveals the share.
  - Without the layer, each seed, the seed of `KeyGen::round` included, must be uniform, secret and used once, and the caller erases it after the call that reads it (`KeyGen::round` reads its seed only on reply 23). The ML-KEM seed, which is kept in the committee's record, is the one exception. No session may be copied or resumed.
- Keep batches in memory only.
  - Drop an expired session or batch before any step, using a clock that keeps true time and that a copy does not rewind.
  - Let each message leave once and whole. A send that fails counts as sent.
  - The coordinator retires a batch before it could expire during a phase.
- Read that clock after each input arrives.
  - Take the period and deadline of a session from a single reading made after its task has arrived; `host::Clock::source` gives both.
  - Let approvals expire too.
  - Drop a `Source` when the session has started. A counter and the fine-grained clock may be mixed into the seed.
- Take a `Share` only from the party's own session or from `Share::read`, and never assemble one from parts. Start a batch only if your ML-KEM key sits at the share's index or at no index. The fields are public for the crates above and no call ties the points to the public part, with the result that a batch under a committee with a lower T reveals the key.
- Store each new share before the last message of key generation or resharing is sent, and never overwrite an existing share. Report a key only after confirm has passed. Use a share only with majority Moulin and its phases.
- Drop a session after an error and at each of these points:
  - a `Prepare`, a `Signing` or the `Reshare` of an old party, after its last message (a phase holds a copy of the pair keys until the caller drops it);
  - key generation or the `Reshare` of a new party, after confirm;
  - a batch with all its phases, after a failed phase; `Signing::erase` empties a phase in place.
- Send the byte of a complaint, and bind each disclosure request to its batch.
- Put a bound on the number of batches you hold and on the size of their sets.
- Have your transport, and the coordinator's, cap the length of each message and bind it to its run, phase and round. The messages themselves do not name these. Without that binding, a late copy or a retry that reaches the coordinator can get an honest party named as a cheater.
- Deliver a refusal or a restart to the coordinator as silence. In a round with fields, an empty message names its sender as a cheater.
- At the coordinator, pass the set of the batch's task to `Online::start`, `Online::on`, `key_file::ask`, complaints and `sealed::handed`. These do not test the set, and with the wrong set they can name an honest party.
- After a failed batch or phase, record the findings once; before doing so, select no set, test no reach and open no batch. Start a new `Selector` for each committee. With one stale name, f cheaters can get an honest party named.
- A machine acting as both a party and the coordinator keeps two batches and passes each call the batch of its role.
- Users accept a key only when it comes in identical reports from T distinct parties that have neither given up nor retired their places, with the hash of the trusted description and an empty old name. This applies up to the first move; after it, a new user gets the key from a trusted source. A first user additionally needs a valid key file on this report, because a key lacking a key file can never move.
- All parties run code that computes the same public values.

## The host module

Through its types, the module `host` fulfils some of these duties for a caller that starts, stores and signs exclusively through it. No proof extends to this module.

Enforced by the host:

- Executes the sealed calls.
- Reads a share solely from bytes under the store key, paired with the old name.
- Accepts approvals of three types, `ToMake`, `ToGive` and `ToTake`, each specifying the new committee. Every start consumes its approval. The caller forms each approval once, from the operator's word for this role.
- Stores a committee's ML-KEM seed, hedge and order number together in one record under the store key (`Keys`). Both seeds are generated from fresh bytes and the order number. At the first approval they are bound to one description, at the index that the operator gives, and to either key generation or one key. After a loss of these keys, `Keys::replace` binds new ones to the committee, which does not list them, and they serve its batches alone.
- Launches key runs and batches on keys that have been read back, and on a `Source` carrying their hedge.
- Joins a resharing as a new party only on a key file whose name, committee and key match those approved.
- Never moves a key to anything but a higher order, and parses the order from the first 8 bytes of the context, little-endian.
- Frames M′, and checks the name in an approval against the sharing.
- Tests its own ML-KEM key as each batch begins, with the consequence that a batch needs keys bound to the committee ([src/host.rs](src/host.rs)).
- Abandons a batch after a test fails in a phase, and abandons one in preparation both on an error and at its last step.
- Erases any phase that finishes, fails or encounters an abandoned batch.
- Decides which key file retires a share.
- Emits a key run's last message only on the share read back from disk, issues a mark only on the last echo, and signs a key file only under that mark.
- At the coordinator, keeps the task's set, runs phases one at a time, and sends a request only once `Led::complaints` has judged the answers to a last reply.

Still the caller's responsibility:

- Supplies `Source`, `Selector`, `key_file::write` and, at the coordinator, `sealed::Keying`. `Clock::source` builds a `Source` with its deadline, and it falls to the caller to enforce that deadline.
- Invokes `Led::complaints` when the deadline for these answers has passed, and again before each round for as long as it is holding a complaint.
- At the coordinator, runs batches strictly one after another and keeps each `Led` together with its phase.
- Passes to `Keying::make`, `take` and `record` what the disk holds in the place of a share for this committee, whole or damaged, and makes the reads for `record`, that call and the write one step.
- Passes to each call that changes the record of `Keys` the bytes that the disk holds, makes the read, the call and the write one step, and keeps no copy of a record that it has replaced.
- Syncs the bytes it passes to `stored` and reads them back.
- Ensures that seeds and the coordinator's strings are fresh, because the same bytes produce the same `Source`s. The strings are also uniform and secret until they are sent. The caller erases its copy of them, and the fresh bytes that it gave to `Keys::draw`.
- Makes all committees of a key write their order in those 8 bytes, the reason being that a genuine key file in another layout can retire the serving shares.

### The store key

The store key is secret and uniformly random. Each host has one of its own, stored apart from what it protects, and it is required to be durable before any share is written. `Kept::marked_again` changes it, where both keys are the host's own. A lost store key renders all shares and marks unreadable.

A record is encrypted under a stream selected by its tag, a design that discloses equal records and lengths. No time is bound to the key, and records that the caller has not tagged are not covered by it.

A false last reply ends the mark once and for all. A consequence is that at T = N the key receives no key file and never moves, as happens at order $`2^{64}-1`$.

Because a store key outlives committees and may have been read before, all bytes it ever hid, copies and replaced records included, stay live until those bytes are destroyed. A change of store key passes to the new key any marks that were planted under a leaked key. During that change, with no key run in progress, the caller writes the new record and mark and reads them back before erasing the old ones. Under rule 3 of section 11, changing the store key counts as a write; it never overlaps a retirement and moves every tagged record.

When a record is damaged, `host::retires` makes its decision from the public key's bytes and the order. These are read solely from this committee's record, not from any default. The host reads key files belonging to this crate's committees and no others.

A writer learns no byte of a tagged record, but removing the record, or rolling it back to an older one, is still within its power. That is the reason anyone who can write to a store of secrets counts as corrupting its party. A false store can be loaded, and by mixing blind writes with loads one can read it, even under a tag. Writing to it is therefore forbidden to anyone else.

## Verification

### Refinement of the unsealed calls

The crate is translated by Charon and Aeneas, with the exception of `host`, `ext.rs` and parts of `key_file`. [Refine.MoulinMajority.refines](../../../lean/ties/Refine/MoulinMajority) is a proof that the calls, with the sealed layer off, refine the model. Its assumptions are 64-bit words, strings shorter than $`2^{60}`$ bytes (at the coordinator, messages to sign shorter than $`2^{59}`$ and the common part of a reply shorter than $`2^{32}`$), lists and sizes from the caller that are in range, and hashes modelled as random oracles.

| Rust | Field of the claim | What it says |
|-|-|-|
| KeyGen, Reshare, Prepare: start, round, confirm, disclose; Batch::sign, Signing::round; Committee::read, Share::read and write | party | the model's bytes and stored shares on every reply, but with no complaint in key generation and resharing and with an abort where the audit draw finds no byte; the tie's kinds of abort, and no panic |
| Preparing, Online, identify, Reply::to; Keying | coordinator | the model's replies and findings, up to a collision of hashes in the replay and an audit draw that finds no byte; Keying and the forming of signatures follow the refinement proof's own specification |
| decode::judge, Selector | selector | the model's verdicts and sets, and its bounds on failed sets after fair findings, which no claim shows of the coordinator; with more than 12 spare parties a pick may stop at its bound on work |
| a game played on these calls | transfer, bounded, unforgeable, fromKeyOnly | a win on the code is a win in the game on bytes, so the bounds that end at MLWE and SelfTargetMSIS or at key-only forgery of ML-DSA-65 with t shown, each with terms for ML-KEM, hold on the code, for up to 2^23 key generations and 2^56 calls, or by [Attempts](../../../lean/ties/Refine/MoulinMajority/Attempts/Main.lean) for up to 2^23 key generations, 2^64 - 256 opened attempts, 2^64 starts and 2^89 calls (about 2^63 signatures at 17 of 25), none of which a call counts; at such counts the bounds are to be read at [counted solvers](../../../lean/ties/Refine/MoulinMajority/Attempts/Counted/Main.lean), whose work [voids the sum over the keys](../../calc/moulin/majority-code-work.py) at the quantum price from about 2^84 calls (2^75 with look-ups priced), for calls under 2^27 bytes and with the relay uncounted; key consistency holds for each line of shares, up to 2^56 calls |
| the same game | the theorem allRead | a forgery or a named key or share counts only against a stored share that reads as points of a key, and each stored share does |

In the game, committees and corrupt parties are fixed first. The game's caller:

- uses authentic committees with no honest key at a corrupt place;
- gives a new party the public part of an honest share;
- draws fresh seeds;
- presents six kinds of abort as silence and each failed step as an empty message;
- discards a repeated session identifier;
- never copies a state.

`Refine.MoulinMajority.same` shows that the code and the game give the same answers. The theorem `signs` is no more than a witness. At a chosen table, the calls of three honest parties reach an accepted signature under a nonzero key, and the response of that signature is tied to the key and nonce held by the code. In that witness, all replies come from the model's coordinator (in key generation, from the tie's own relay), and the public part is not read from the coordinator's code. The table is degenerate, with a stand-in KEM, an H that is constant everywhere but at three points, and a t1 that reveals s1.

[Refine.MoulinMajority.hashes](../../../lean/ties/Refine/MoulinMajority/Hashes) widens the claims on single calls, but not the bounds, to all hash functions and ML-KEM calls that meet two premises. One is that each stream of ExpandA holds 256 values in 1,344 bytes; the other is that the ML-KEM calls return, give keys of 1,568 bytes and refuse a key without reading the coins. Neither premise is shown for the real calls. The sampling loop of ML-KEM is unbounded and untranslated, so its returning is itself a premise, and in the case where it does not return the claims are silent ([bounds](../../../lean/BOUNDS.md#s69)). Digests that match falsely amount to a collision on named inputs, and that probability is left unbounded.

The refinement proofs omit the sealed layer, `host`, `key_file`, `Signing::erase`, the hooks of the crates above and approvals. A call of `sealed`, of `key_file` or of such a hook on the same key lies outside the bounds. The proofs also say nothing of strong unforgeability, the probability that identification names a cheater, timing or wiping.

The refinement proofs rely without proof on:

- ML-KEM (`ext.rs`);
- the compiler, and both translators with the edits that `translate.py` makes;
- the models of the standard library and of moulin-core's hash calls, streams and secret vectors (`Refine.MoulinCore` links them to Keccak one call at a time);
- ExpandA's streams in full: the game draws whole matrices, the proof lays each entry out in the first 1,344 bytes of its stream, and no term pays for a stream that runs short ([bounds](../../../lean/BOUNDS.md#s25));
- allocation that never fails.

In `mutants.tsv`, each mutant marked kill breaks the proof, whereas the other four rows leave every value intact and pass. Of the seeded mutants (`mutants.py --auto 25 --seed 1`), 22 break this proof or one on the sealed layer, with one more halting it at Lean's limit. One sits in `key_file::read_on`, which is not translated; another alters a value that is overwritten before it is read.

### The sealed layer

These calls are wrapped by the sealed calls, which the duties require. [Refine.MoulinSealed.refines](../../../lean/ties/Refine/MoulinSealed) proves refinement from the module `sealed`, except for `Layer::keygen` and `Layer::keygen_on` outside `KeyGen::start`, `follow_keygen` outside `Keying::keygen`, and the call `committing`, to the model of the layer. That model wraps given inner calls. The proof covers:

- the draw;
- the starts;
- the outer tests, in order;
- the step of the transcript hash over the list of hashes;
- sealing and handed tags;
- the disclosure;
- ending a session after a refusal.

Up to the online phases, a batch tracks the model's process step for step if the inner steps return and agree in kind, in the bytes they send, in the identifier and in where the commit point falls. The claims take as a premise that a party seals at most $`2^{25} - 48`$ bytes. For key generation, resharing and the coordinator, the refinement proof targets a specification particular to those parts. This proof is broken by the mutants in `sealed-mutants.tsv`, while the harmless rows in that file pass.

### Bounds for sealed batches

[Refine.MoulinSealedBound](../../../lean/ties/Refine/MoulinSealedBound) transfers bounds to the parties' calls of sealed batches and online phases. The attacker there may name seeds and copy processes. Suppose that for all keys, each session has an honest signer whose calls lie on one line. Then a classical forgery or a recovered secret costs a key-only forgery of ML-DSA-65 with t shown, at 1.07 times its power 511/512, plus $`2^{-133}`$, for each key, summed over the keys, in addition to the terms of the sealed game on bytes. For calls in superposition, root forms of these bounds hold. Their collision terms suffice to make them vacuous from roughly $`2^{168}`$ calls, classical or in full depth. With $`W`$ calls in $`D`$ layers, a generic search over the challenges, of which there are about $`2^{225}`$, succeeds with probability approximately $`4DW/2^{225}`$, and the reduction spends four calls in four layers per call. On this estimate, the sum over $`2^{23}`$ keys becomes vacuous when calls times layers reach about $`2^{225 - 23 - 2 - 4} = 2^{196}`$, that is, $`2^{98}`$ calls in full depth.

The claim is made under:

- at most f static corruptions, $`2^{23}`$ keys and $`2^{59}`$ steps (roughly $`2^{51}`$ signatures at 17 of 25), or, by [Ids](../../../lean/ties/Refine/MoulinSealedBound/Ids/Main.lean), $`2^{59} - 1`$ batch identifiers within $`2^{78}`$ steps, a count exceeded by about $`2^{60}`$ steps without approval (a win under more identifiers is not counted; [bounds](../../../lean/BOUNDS.md#s84));
- random oracles;
- tasks, replies and requests shorter than $`2^{60}`$ bytes: the game refuses longer ones, and the games with resharing below also refuse strings for a key file from $`2^{58}`$ bytes on ([bounds](../../../lean/BOUNDS.md#s102));
- a set-up on one committee over ideal channels;
- a caller that makes no other call on the share, a key file or a batch for three rounds among them, and that conceals empty last messages;
- approvals that also name the signers and the attempts, a stronger demand than the duties above make.

The claim does not cover runs that make or move keys, ML-KEM, the coordinator, strong unforgeability or the work of the reduction. As written, this work voids the key-only term within these counts: at $`2^{128}`$ calls with no step over $`2^{23}`$ keys, and from roughly $`2^{48}`$ steps for one key ([below](#key-generation-and-resharing)). Each mutant marked kill in `bound-mutants.tsv` breaks this proof in a lemma of the two refinement proofs above. These mutants do not, then, test the statement of this proof apart from those two proofs.

### Key generation and resharing

The folder [Keys](../../../lean/ties/Refine/MoulinSealedBound/Keys) substitutes sealed key generation on one committee for the set-up.

- The largest term at $`2^{23}`$ keys is the key-only one. If each step has a start, the ML-KEM terms, including two advantages under many keys, dominate the others. All ML-KEM keys are output by ML-KEM's honest key generation. This bound and those below that make or move keys ask that no seed give a blank key ([premises](../../../lean/BOUNDS.md#s69)).
- The root forms become vacuous once full-depth calls reach $`2^{125.5}`$; for one key, by estimate, they do so from $`2^{113}`$, through [the search among challenges](../../../lean/README.md#what-does-no-theorem-here-cover).
- The game's goal includes the cap of $`2^{23}`$ identifiers of key generation: a win under more does not count, so about $`2^{24}`$ steps at one honest machine void the claim ([bounds](../../../lean/BOUNDS.md#s85)).
- The claim assumes a caller that spends no attempt through other calls and signs no key file. The duties above ask for a key file after confirm, and a caller that signs one is outside the claim.
- Hashes and streams are models, and it is not shown that any run within the premises stores a share.

The folder [Moves](../../../lean/ties/Refine/MoulinSealedBound/Moves) brings in sealed resharing among up to 256 fixed committees, each within its bound.

- A party signs key files on approval without testing a mark, and reveals whether confirm has passed. No key file is read in this game.
- The claims do not state that a history of the specification with a move is a run of this game.
- Each new party must start on a public part stored by an honest party. Any other start voids the claims for all keys.
- This game has no run that is shown to sign.

Against an attacker that neither copies a process nor repeats a seed, the goal contains neither the honest signer on one line nor a cap. The folders [Starts](../../../lean/ties/Refine/MoulinSealedBound/Starts/Main.lean) and [Keys/Starts](../../../lean/ties/Refine/MoulinSealedBound/Keys/Starts/Main.lean) provide the bounds of the set-up and of Keys, with one extra term and within about $`2^{78}`$ steps, if callers make at most $`2^{64} - 1`$ starts in total, $`2^{59} - 1`$ at the least honest signer of a batch, and no more starts of key generation than the cap (about $`2^{63}`$ signatures at 17 of 25). At the same counts, [Moves/Starts](../../../lean/ties/Refine/MoulinSealedBound/Moves/Starts/Main.lean) gives the bounds of Moves, behind an ideal test of new parties, provided that starts of key runs do not exceed the caps. The crate does not count starts, and no approval is needed for a start. A cap at each machine yields $`2^{59}`$ batches for one fixed signer set and roughly $`2^{56}`$ otherwise. Every key generation, and every retry, uses one start at each honest member (17 starts at 17 of 25 with 8 corrupt); the key-only term is charged per start that the cap allows. As written, the reduction is cubic in the steps and, from about $`2^{53}`$ steps at a cap of $`2^{23}`$, voids the key-only term. With no step the relay voids it from $`2^{110}`$ oracle queries that read an entire stream, and at $`2^{128}`$ queries the reduction's scans of lists void one key from roughly $`2^{44}`$ steps ($`2^{48}`$ after an ideal set-up), with private oracles free ([computed](../../calc/security/resets-moulin-majority-work.py)). Hence at these counts the bounds are non-vacuous only for a reduction that indexes its records, which is [counted on paper](../../../proofs/resets-moulin-majority.md#the-work-of-the-reduction), for the paper proof, and tied to no Lean claim.

The mutants marked kill in `keys-mutants.tsv` and `moves-mutants.tsv` break the proofs of Keys and Moves in the same manner. The second proof is broken by those in `file-mutants.tsv`, in some cases only because the proof follows the code.

The folders [Chosen](../../../lean/ties/Refine/MoulinSealedBound/Chosen) and [ChosenMoves](../../../lean/ties/Refine/MoulinSealedBound/ChosenMoves) give corrupt members the choice of their ML-KEM keys and of the free bytes of committees. They assume a caller that starts a key run only on bytes with the true threshold, size and honest keys. That condition is an ideal test, one that no party can perform. They inherit the other limits of Keys and Moves. A caller that also runs a batch for three rounds on the key is outside these four bounds too. The mutants marked kill in `chosen-mutants.tsv` and `chosen-moves-mutants.tsv` break these two proofs in the same way. Each mutant marked kill in `confirm-mutants.tsv` breaks the proofs of Moves and ChosenMoves in a lemma of the underlying refinement proofs.

### Adaptive corruption

In the folder [AdaptiveMoves](../../../lean/ties/Refine/MoulinSealedBound/AdaptiveMoves), the game of Moves gains corruptions between calls, up to f in each committee, under the premise that every ML-KEM key is honestly generated. The code makes and moves each key. The error in the check is larger than in Moves. The cap of 256 committees is lifted, one small run outside the premises signs after a move, and all other limits of Moves are in force. A corruption reveals the stored shares, the ML-KEM seed and secrets, the hedge and the model's memory, not this code's state. The claims therefore do not speak to real corruption of a machine that has run a key generation, a resharing or a batch, as every machine holding a share has. If any committee, even an old one, sees more than f corruptions, the claims lapse for all keys. Lean does not account for the work of the reductions. A hand count at 256 machines and $`2^{59}`$ steps puts the work of AdaptiveMoves as written above $`2^{186}`$ steps, enough to void its bounds even for one key ([statement](../../../lean/ties/Refine/MoulinSealedBound/AdaptiveMoves/Statement.lean)), and [the statements](../../../lean/ties/Refine/MoulinSealedBound/THEOREMS.md) offer no range in which these bounds are non-trivial.

AdaptiveMoves is broken by the mutants marked kill in `keys-mutants.tsv`, `moves-mutants.tsv` and `confirm-mutants.tsv`. Each mutant breaks the proof at a lemma of the refinement proofs that the folder builds on.

## Tests

All sessions are run in the tests against cheating parties and a cheating coordinator. `vectors/refusals.txt` fixes what a party answers when tasks, requests or replies are changed. `tests/mutants.tsv` is a list of source changes that the tests catch.

A further set of tests checks kept and opened values against the clear layer, in batches with the sealed layer both off and on. These tests:

- move the masks all together, each by an amount set for that mask;
- find the ranks of the deals when f parties are corrupt;
- count the secret streams and trace their keys.

FULL=1 turns on the large sizes. `tests/faults.tsv` lists faults that leave signatures valid and violate a premise on secret randomness, and the files in [runs](runs) record which tests detect them, each under its command. `tests/laws.rs` plays two premises of the proofs: a machine replays from its store and calls with few hashes ([counts](runs/replays.txt)), and the module `host` drops an old party with its last message.

## Differences from the specification

- Except in the module `host`, the crate neither stores a mark nor reads an order number. For a report, the old name comes from the caller, and a stored share does not name the sharing that came before it.
- Before a batch, only the module `host` tests its own ML-KEM key.
- The sealed calls are the only ones that refuse a key listed by both committees of a resharing.
- When the layer is off, no hedge is used, and a draw's purpose is given as a number.

## Limits

- When the sealed layer is off, the key can be lost to a repeated seed or a copied process before the commit point. When it is on, the key can still be lost to a copy of all honest signers of a ready batch.
- There is no transport, storage or clock in the crate; moving bytes and reporting silence fall to the caller.
- Neither key generation nor resharing identifies anyone. [Around 4%](../../calc/moulin/keys.py) of key generations end by refusing their key (`Abort::Retry`), and a cheater can force that outcome.
- [About four in ten](../../calc/moulin/majority-rate.py) attempts end without a signature, and the coordinator spends another.
- With the sealed layer on, a plain batch of 32 attempts on T parties peaks at 153 to 170 MB of heap at each of 2f + 1 parties (T = 3, 7, 17 and 67: 153, 157, 165 and 170 MB, including 4 MB of tables). Sets of 25 show the same figures; at T = 3, sets of 64 and 128 reach 232 and 457 MB. The other parties of a larger set use 61 MB, and the coordinator uses 0.8 GB at 17 of 25 and 4.1 GB at 67 of 100 ([runs](../../experiments/party-heap/runs/majority.txt), [program](../../experiments/party-heap/examples/majority.rs)).

## Constant time and wiping

On x86-64 and x86-64-v3, the script `ct.sh` checks a single sealed run per session, runs that go through the `host` module, and some runs without the layer, with key files, disclosures and replays. In this crate it finds no branch, index or division that depends on a secret. The check treats the stream that encrypts a stored record as public and follows only the bytes under it.

Wiping secrets on drop is done on a best-effort basis.

- The parties' sessions and batches and the store key keep their secrets on the heap. Moving one of them therefore copies none of those secrets.
- The coordinator's two strings are held in a box that is wiped on drop. Calls below the `host` module receive them by value, which leaves the caller's copy in the caller's stack frames. A string that a failing round did not send can likewise persist in the dropped reply.
- Large transient parts of a state are kept in boxes, and as a result their empty slots bring few old stack bytes along. Tests check these boxes, in most cases through their sizes.
- On a best-effort basis, calls made by the parties overwrite the stack they used. Some hooks from the crates above leave this to their caller, for example `Signing::start`, `Batch::spend`, `Source::draw` and `Layer`'s calls.

`tests/wipe.rs` tests this against a painted stack under both the test and release profiles. It can detect only painted bytes not overwritten by an earlier call, within states and within freed blocks of up to 64 KiB. Across sealed sessions of parties and coordinator where no round fails, no run it finds is longer than 8 such bytes. The one exception is a 16-byte run in the coordinator's completed key generation or resharing.

## See also

[moulin-majority rows](../../../benchmarks/designs/moulin-majority.md), [moulin-packed rows](../../../benchmarks/designs/moulin-packed.md), [Lean model](../../../lean/MoulinMajority), [translation](../../../lean/ties/Rust/MoulinMajority).
