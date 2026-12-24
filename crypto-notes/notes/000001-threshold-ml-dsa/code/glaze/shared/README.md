# pingo

This crate implements Pingo following [the specification](../../../specs/pingo.md), and that includes its default form.

## Overview

Pingo adds a check on shares to Glaze. Any T of N parties can sign under one ML-DSA-65 key, and an unmodified FIPS 204 verifier accepts the signatures. The threshold is T = 2f + 1, f or fewer of all N parties are corrupt, and the coordinator is untrusted. Of the T signers, T' are active in each block. They draw nonces as Glaze prescribes and mask their scores before sending them. An attempt pairs one nonce with one challenge. It passes if the sum of the scores and a shared geometric coin falls within a window. Each score then comes with a proof of about 3 kB, built on shares that all signers derive from common seeds. The result of checking these proofs is never opened. The check outputs either the keys that unlock the responses or uniform values.

These rows (T, N, T') are supported: (5, 5, 3), (5, 7, 3), (5, 7, 5), (5, 9, 3), (7, 10, 4), (7, 10, 7), (9, 13, 7), (9, 13, 9), (13, 19, 13) and (17, 25, 17).

## Forms

Three forms are implemented:

- The base protocol is the plain form.
- The bound form, which the module `bound` contains, stays secure despite cloned processes and repeated bytes as long as key generation and each pool include one *good* party: an honest party whose bytes and state never have a second holder.
- The default form, form 3, is the bound form plus one feature. If no process is cloned and the fresh bytes of the parties are uniform and unseen, its proof under adaptive corruption avoids guessing the corrupt set. The code calls it `Form::Late`, and the specification and the demo default to it. Each pool runs one round longer. With spare commitments, five rounds on average follow the message, at [2 to 4% more bytes](../../calc/variants/shared_late_costs.py) than the plain form.

## Assumptions

The theorem is proved under these assumptions:

- for ML-DSA-65, MLWE with continuous errors (rung 3 of the [ranking of assumptions](../../../map.md) in the note) and SelfTargetMSIS;
- for key generation, ML-KEM-1024 and ML-DSA-87;
- SHAKE128, SHAKE256, cSHAKE256 and SHA3, modelled as random oracles;
- a classical adversary with static corruption;
- bounds on counts that are not kept by the code.

Every part of $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ is public, the same choice that Rime makes. [The page](../../../ideas/test-hidden/pingo.md) presents the idea, and [the proof](../../../proofs/pingo.md) proves it.

## Running

The demo runs with `cargo run --release -p pingo --example demo [T N T'] [plain | bound]`. The tests run with `cargo test -p pingo --all-features`, and the benchmarks with `cargo bench -p pingo --bench rows [-- quick | 5-of-7 | 7-of-10 | 9-of-13 | 13-of-19 | 17-of-25] [form=bound | late]`. Other examples measure individual parts, and each gives its command in its opening lines. `engine`, `engine_parts`, `keys`, `parts`, `squares` and `prime_squares` report timings, and `keycheck` and `memory` report memory use. `second_pass` counts the attempts that pass on two messages after all signers have been copied. Reports of these examples, except `engine`, are in [runs](runs); for `keys` the report covers loading.

## Specification and code

| Part of the specification | Code |
|-|-|
| Rows, entries, tables (section 3, and Table 6 of section 6) | `params`, `coin`, and `ramp` for Table 2 |
| Key generation, store, shares and rests, key check (4) | `keygen`, `key`, `ramp`, `shape`, `memory` |
| Streams, masks, points, keys and blinds (5) | `stream`, `seeds`, `field` |
| The engine for the coins (6) | `engine` |
| Direction, rotation, radius, nonce, steering, score (7) | `latent`, `nonce`, `round`, `steer`, `score` |
| Entries, squares, folding, check value (8) | `relation`, `squares` |
| Name, Coins, Roots, Toss, Ready (9) | `session::Pool::{name, start, coins, roots_due, roots, toss, ready}` |
| Commit, Reveal, Score, Prove, Answer (9) | `session::Pool::{commit, ahead, reveal_for, score, prove, answer, close}` |
| Names, hashes, trees and encodings (2, 9) | `names`, `tree`, `wire`, `hash` |
| The coordinator and Combine (9) | `coordinator` |
| The bound form (13): keys | `bound::{describe, KeyGen, Relay, verify, load}` in `keygen/bound.rs`, `key/bound.rs`, `ramp/carry.rs` |
| The bound form (13): signing | `bound::{Pool, Coordinator}` in `session/bound.rs`, `coordinator/bound.rs`, `names/bound.rs`, `relation/sealed.rs` |
| The default form (13): echo, radii, veils and relation | `bound::Pool::echo`, `bound::Coordinator::echoed`, and the files `late.rs` in `session/bound`, `latent`, `nonce` and `relation` |

## Obligations of the calling program

The theorem holds only when the calling program does the following.

- *Seed and description.* Obtain the key's description over a trusted channel. Whoever forms a description refuses a [blank](../../../specs/definitions.md#blank-keys) identity key, which `describe` does not test. Draw a lasting seed of 64 new uniform bytes that nobody else chooses or sees, and use it for one description and nothing else. Before the first run sends anything, durably record the description's `keygen::digest` beside the seed, and never write a second digest. Never send a message from a run on any other digest. Supply each later `start` with the stored value from disk; `start` refuses any other description. A restore to a state from before this write makes this check void. If a seed has been used for a run without such a stored value, it must not be used for any further run. After the party's own load of the named kid has passed, and neither earlier nor on the coordinator's instruction, erase the seed along with every run in flight.
- *Runs of key generation.* Provide each run with 64 fresh secret bytes, which must never repeat under one lasting seed, and cap the number of runs on a description. Hold a run only in memory, and do not clone, resume or reveal it. If a run fails or stalls, wipe it, but keep any string that the run has already written.
- *The `Next::Certify` string.* Write the string to durable storage before the last message is sent, and never discard it on the coordinator's instruction. Save it to a file under the party's number and under the kid that `keygen::named` reads from the string. Every retry writes a new file. Keep it unmodified, alongside the description and the certificate. Pass `load` the kid and the number under which the string is stored and compare them with the ones in use; do not re-read them from the string. A load counts as the party's own, for its statement, its wipes and the erasure of its seed, only if this kid is the one that the group uses or that the statement will name, and this number is that of the party that loads. Every such string must remain secret until it is wiped, including the strings of other runs, of a retired key and of a run without a certificate. Strings of other runs on the description may be wiped only after the party's own `load` of the named kid has passed. Obtain that kid from this description's group, over its channel, and supply this description to `load`, never one looked up by kid. The wipe and the seed erasure cover this description only. Should the signing machine later be restored to a state preceding `Next::Certify`, the string is lost, and the statement described below does not reveal that loss.
- *Naming the kid.* For a description the group names a single kid and never a second one, and it keeps this name in a record that is never restored. Naming the kid and using its key must wait until each party has stated, under this kid, that it has loaded it on the signing machine. That machine's operator makes the statement on the description's channel. The statement names the kid and the party, and it is made under a key listed in the set-up and held by no snapshot. A message from the coordinator is no substitute for it. The record and the certificate are public, and a party hands them to anyone. Give `verify` the kid that the group names on the description's channel. Never give it a kid that arrived with a record or was computed from a record, because another certified record on the same description can hold a planted key.
- *Builds.* In the bound forms, supply key generation and `load` with a build-and-platform digest that is distinct for any two builds or platforms of one party, even if they differ only in a compiler or its flags. This digest is not tested by any call. Compute it afresh on every call, and do not read it from a store, a record or a message. When the build or platform changes, discard the pools, the runs and every `Store` and `Key` held in memory, as these retain the old digest, then load the key again. Keep the strings of `Next::Certify`. In all three forms, a store may be loaded only on a build that computes roots, pieces, noises, shares and rests from the seeds in precisely the way the run did, and that performs no test in Shape that the run did not perform. No call checks these values against the run's. A refusal at load would disclose a verdict under a live key, and a second noise on one group discloses more of the pieces. A change of rules takes new keys and, for each form that it reaches, a first byte of the description that no form has taken. The lists `RULES` and `TAKEN` in `keygen.rs` keep a build from taking a byte again only while no row of `RULES` is edited, and they do not know which forms a change reaches.
- *Fresh bytes.* Pass `name` 64 fresh secret bytes that are not retained, so that a lost pool restarts with new ones. Supply 32 fresh secret bytes apiece to `roots`, `commit` and `score`; they are hashed with a seed of the store. In the bound form, fresh bytes go only to `name`, `commit`, a run of key generation and `Coordinator::new`, and no peer chooses those bytes. Peers also do not see them, apart from the bytes of `Coordinator::new`, which are carried unchanged in the request of Name and so are used for no other call. If the host's source of randomness can repeat (the host is the machine that runs the party, with all parties and processes on its store), overwrite a fixed 16-byte field of every call, once, with a number. This number must differ, over all processes, between any two calls on one store and between any two runs under one lasting seed, and no restart or restore may roll it back. In the plain form the number also differs between stores that read one source, and a bare clock, which repeats within a tick, does not serve.
- *Pools.*
  - Pick the key and the signer set.
  - Put bounds on a pool's blocks and on a block's attempts (`Pool::name`), and on the number of pools in flight.
  - Discard pools that sit idle.
  - Receive a pool's messages from a single authenticated coordinator, over a transport that delivers each message once.
  - Hold a pool in memory only, never cloning, storing or resuming it. A message may be resent only as the bytes that a call returned.
  - Use `Pool::close` to close every block that stops short of the end of Answer. `Pool::close` works on a ready pool only.
  - No decision to close or to refuse may depend on a secret of a store or a pool.
  - Pass `Pool::reveal_for` nothing but an `Approval` issued by the application, which approves one context string and message for one description, key, signer set and party. The call cannot tell two groups on one description apart, so enter a description [for one group alone](../../../specs/definitions.md#reports-and-committees). The approval's did, kid, set and party must come from the application's own record, with the did taken from the trusted description and never from a `Group`. Do not take any of them from the pool, the store, the link or a request.
  - A single `Approval` covers any number of blocks.
- *Memory.* Impose an address-space limit on key generation. Run both key generation and pools without swap and without a core file. Provide each open pool with memory for the greater of two amounts:
  - the peak of the engine;
  - its points of kappa (up to 0.26 MB) plus everything its blocks can keep.

  `Pool::stored` counts what a ready pool keeps: up to 0.3 MB, which holds these points, 16 kB per block and 0.3 kB per attempt. On top of that come 25 kB per scored attempt, 0.3 MB for a proved block, and 9 kB per other active signer of a block after `ahead`. Add to the greater amount what a single call on a block needs while running: up to 1.5 MB, plus 10 kB per attempt of that block. Bounding the number of blocks that stay open reduces only what the blocks keep.

## Verification in Lean

Parts of the source are translated to Lean. The theorems in lean/ties/Refine/Pingo are refinement proofs from code to model. Apart from those on the rules of a text, each one says that a part of the code, run on 64-bit words and in stated ranges, computes functions of the model in lean/Pingo, or of Lean texts that the tie writes from the specification, and does not panic. None of them states a bound on an adversary. Because the model and its game cover only the plain form, the bound forms, the default form among them, are tied to a text of the specification rather than to any game. The top theorems and the way to run the check are in [the Lean guide](../../../lean/GUIDE.md), while [security/coverage.md](../../../security/coverage.md) describes the Lean coverage across the whole note.

| Rust | Theorem | What it says |
|-|-|-|
| `field` | field | The operations are those modulo the model's prime, and `decode` refuses exactly the numbers from the prime on. |
| `wire` | wire | On any bytes, each read takes a value or refuses. Each encoding has one form, and six forms of input to the hashes are one-to-one. |
| `params`, `coin` tables, `squares` | tables | Rows, derived numbers, sizes, shells, turns, the window and the programs for squares are the model's. |
| `names`, `tree`, `hash` | hashing | Names, commitments, `open`, trees, masks and the challenge are the stated hashes and the model's functions. |
| `stream`, `seeds` | sharing | The four lanes are Keccak-f, and masks and points are the model's values and points of pieces from these streams. |
| `relation`, locks, bits | folding_tie, proving | They are the model's Entries, Fold and Point, with coins from cSHAKE256, and its points of keys, blinds and bits. |
| `score` | scores | `rounded` is the model's score in fixed point, with its real constants. |
| `latent`, `nonce`, `round`, `wide` | draws | `fix`, `draw` and `build` are the model's programs Fix, Latent and Nonce on the words of their streams, if the rotation, group and shape lie in stated ranges and each rounding of `build` ends within 2^56 turns. No law of a value is shown. |
| `steer`, `twist` | steering, rotating | `steer` gives the model's choice under the rules of the specification. `twist` reads the vectors of Glaze's integer program, if the value that the floating-point code proposes is the program's wherever it does not leave the choice to the program. |
| `engine`, apart from `Relay` | engine, engineOwn, codeOwns | On any bytes, `start` and `step` never panic. They give the message, refusal or output of the model's engine on the circuit for the coin, with streams and chain from cSHAKE256, if the allocator never refuses. The model's bound is not carried over to the code. |
| `shape` | keyCheck | On any rest of eleven polynomials, `shape` gives either the model's kappa with its inverse and phi, or the test that fails. A rest that passes leaves room for the pad. |
| `key`, `ramp`, `memory` | stored, glued | `Group::read` takes any bytes. If the allocator never refuses, `Store::key` refuses on a wrong signer set, a failed draw or a failed key check. Otherwise it gives the shares and rests of the model's dealer on pieces from the streams, in a key that meets the premises on key and shape. No claim joins a record's public key to the pieces that a store holds. |
| `keygen`, apart from `Relay` | keying, reloading, rounds | Suppose ML-KEM and ML-DSA-87 compute some functions and the allocator never refuses. Then, on any bytes, `enrol`, `digest`, `named`, `verify`, `load`, `start` and `reply` never panic and give the value, message or refusal of a Lean text of the five rounds, unless a stream of masks holds too few values below q. In this text, three things hold. The string of round 5, filed under the kid of its record and its party, loads under a certificate that verifies; this needs the description to pass its test and names and seeds to have their lengths, which is not shown for runs. Runs that form one record hold each owner's entry, or a hash collides. Runs of all parties that pass round 3 on the same name, description and coins end, on the relayed messages and unless signing gives no value, with one record, in which masks cancel if the roots of pairs are equal. The model has no such steps. A commitment binds no byte of a contribution, and nothing is said of hiding. No witness goes from round 1 to a later round or passes round 3. |
| `session::Pool` | session, ownDraws, ownEngine, ownSteering | Suppose the engine, the draws, the rotation and the steering compute some functions in stated ranges. Then, for a well-formed key and an allocator that never refuses, each call but `stored`, on any bytes and in any order, never panics. It ends unless a call below it or the draw of a score does not end, and it gives the reply or refusal of a Lean text of section 9. The engine meets the first premise. Steering and rotation meet it under two laws on floats, and the three draws meet it if each rounding ends within 2^56 turns. |
| `Coordinator::answered` | combining | On any replies it refuses, or assembles a signature on the sum less the locks. FIPS 204 accepts each signature that it gives, on a true hash, the matrix of the key and a challenge of full weight. |
| the text of section 9 | rules | Each step replies at most once on a block. Answer, or a refusal past the test of the approval, uses the block up. |
| the same calls, beside the game | game, tableApart, codePlays, atPrograms, composed | Suppose strings, steering, coins and draws are values that the model can give. Then each outcome on an approved message, apart from the bytes of the engine's messages, is one that its party with ideal coins can give, under oracles and tapes read from the streams, with covers by exclusive or. Distinct calls of the oracles in stated ranges (rotations and FIPS 204's hash left out), and distinct cells of active parties in the table of one block, read distinct places; no claim keeps the steps in these ranges, or sets tapes of distinct groups, or oracles, tapes and draws, apart. A loaded key with the crate's own calls meets these premises under three conditions: ML-KEM and ML-DSA-87 compute some functions, laws hold on two calls that read floats, and each rounding ends within 2^56 turns. Only the part on ML-DSA-87 is shown (`Laws.identities`), [tests](tests/laws.rs) play the two calls, and no witness reaches a key. |
| `load`, `Store::key`, `name`, `start` | feeds | On the terms of composed, once the first three calls have given values, some world with this key and the code's calls meets the premise of game, and `start` on any bytes gives the reply or refusal of its step. Later calls are left to composed and codePlays. |
| `bound::Pool`, form 2 | boundSession, boundRules | Under the premises of session, and if the allocator never refuses, each call but `stored`, on any bytes and in any order, never panics. It ends unless a call below it or the draw of a score does not end, and it gives the reply or refusal of a Lean text of section 13. In one pool of this text, each step replies at most once on a block and never after a later step, and a refusal past the test of the approval uses the block up. The model has no such form, and nothing is claimed on clones. Witnesses show single replies of Name, Reveal, Score and Prove in the text, and none in the code. No witness reaches Ready, on which the steps from Commit to Answer rest. |
| the table beside the game | tableFull | Each cell is a written reading of the bits at its place. |
| the texts of forms 2 and 3 | boundGuards | An active signer reveals only on its own cm at its slot and under the covers of all other signers, scores only after (C7) and proves only after (C8), with the proof that state and request fix, or zeros, under the seal. On blocks below 2^16, Answer replies only if the sum lies in the window, the proof of each slot, read from the request at its place, climbs to its root and no other signer's rotation is void. Each nonce of form 3 is drawn under its veil. No claim says what the tests give against an adversary. |
| `bound::{KeyGen, verify, load}` | boundKeying, boundComposed | As keying, for the text of section 13; reloading and rounds do not carry over. A loaded key meets the premises of both forms on the terms of composed, none of which is shown, and no witness reaches a key. |
| form 3 | lateParts, lateSession, lateRules, lateDraws | Radii, veils, nonce and relation compute stated programs on the model's functions, with shifts, veils, sizes, centres and two equations as the refinement proof reads form 3. On the terms of boundSession, each call of a pool gives the reply or refusal of the text of form 3. This needs radii and veils to end, and the latent and nonce of form 3 to compute some functions in stated ranges; they do if each rounding ends within 2^56 turns. No law of a value, soundness or hiding is claimed, nor what the echo binds. |
| the texts of the bound forms | boundMeets | On one signer set with equal pair keys, the gate, pass and tag from one signer toward another are those that the other expects. The plain and the bound text refuse each other's descriptions, and both ends of each shell of size m lie within 2^(m+1) of the centre of its radius. No claim says that an honest run passes. |

These theorems depend on a bound on bytes and a bound on steps. Full weight in combining means that SampleInBall finishes within the 256 bytes read by the code and by the theorem's verifier ([bounds](../../../lean/BOUNDS.md#s4)). The model's rounding yields a value only if it ends within 2^56 turns, a limit the code does not impose ([rounding](../../../lean/BOUNDS.md#s38)). Wherever the model's program has a value, the nonce, plain or under a veil, equals the model's. Everywhere else the code never terminates if every rounding ends within the limit, and otherwise no claim is made ([nonces](../../../lean/BOUNDS.md#s37), [form 3](../../../lean/BOUNDS.md#s39)).

The translation omits:

- `bound::Coordinator`, each `Relay` and `describe`;
- the getters, and the calls of `ext` into ML-KEM;
- the two calls of the rotation that read floats;
- the other steps of `coordinator`;
- the code under the features `parts`, `dealer` and `lab`;
- the compiler, the translators and the models of library calls;
- timing and wiping.

The translation treats `memory::Wiped` as `Box`. Each mutant marked kill in `mutants.tsv` and `mutants-parts.tsv` breaks at least one proof about this crate or about [glaze-helped](../helped).

## Tests

The tests take sessions all the way to the stock verifiers.

*Refusals.* Tests cover refusals by the session, the engine and key generation, and each such test has a passing counterpart (`tests/refusals.rs`, `edges.rs`, `engine_cheats.rs`, `keys.rs`, `key_edges.rs`, `filed.rs`). `tests/names.rs` feeds a pool approvals meant for another description, key, set or party. Every numbered test of the specification is exercised like this, here or in the files named below. A further set of tests checks that a step that fails ends its pool or uses up its block.

The tests never reach a check that an earlier one makes redundant:

- the squares of (R1), (R3), (R5) and (R6) once their range has passed;
- lengths inside a part cut to its length;
- rows, records, sets, turns, stages or slots tested earlier.

*Key generation and mutants.* The unit tests in `keygen` shift a padded contribution, put false strings behind true ones, read one under a guessed pad and repeat a run's bytes under another name. For each there is a counterpart that plants or spoils the key. `tests/mutants.tsv` is a list of small changes that the tests catch. In the tests, key generation runs with at most 13 parties. The benchmark runs it on all five cells, at 17 of 25 only when `keygen=run` is set.

*Cheating.* None of the false scores or false carries in the tests opens a lock. Each of them gives a signature if every signer drops the rule that stops it (`tests/scores.rs`, and `tests/cheats.rs` for the relation alone). The accepted sum has no bias along its shift, but the sum over all attempts does.

*The bound and default forms.* In the bound form, `tests/bound.rs` covers the refusals, and `tests/copies.rs` and `src/keygen/bound/tests.rs` run clones of one party beside good ones. Tests of a second content, commitment, proof, rounding, coin, list and verdict are matched by counterparts in the plain form, with the rule left out, or with every party cloned. The first two files are also run under the default form. `tests/late.rs` and `late_cheats.rs` cover a false toss, a radius chosen after the challenge and cells read before the party is corrupted, and each case has a counterpart without the rule.

*Hostile messages and vectors.* Altered messages do not cause a panic (`tests/hostile.rs`, `hostile_keys.rs`). The [vectors](vectors) pin down the programs, two wide pools of the engine, and full runs on four of the ten rows, some of them beyond block or attempt 255. For every row, `tests/vectors.rs` also holds the numbers in Tables 1 and 2 of the specification.

*Second programs.* `tests/latent_points.py` and `tests/shape_points.py` generate vectors/latent.txt and shape.txt. [reference/pins.py](reference/pins.py) and [pingo_sums.py](../../../specs/reference/pingo_sums.py) compute values that unit tests contain as literals. [The program for helpers](../helped/reference) replays vectors/engine.txt. These run with `bash check.sh reference glaze-latent glaze-shape pingo-rows pingo-constants pingo-claim pingo-late-claim pingo-squares shared-engine`. Written from the specification, [reference/runs.py](reference/runs.py) produces every line of the full runs and of key generation in all three forms, on honest messages. It runs with `bash check.sh reference shared-runs shared-bound shared-late shared-bound-keys shared-far`.

## Limitations

- *Pools.* The stores of any f + 1 signers of a recorded pool open the pool's coins and masks at any later time, and through them its scores, each kappa and the entries of every proof. In the plain form, a cloned pool exposes the difference of two directions (as `tests/scores.rs` shows), and two answers on one nonce expose a share. A clone taken after `commit` [scores and proves again without any co-signer](../../experiments/attacks-pingo/tests/plain_copies.rs)<sup>measured</sup>. Over many signatures this leaks its rests, and from them the key when T' = f + 1. Bytes repeated at `name` act the same way in any block in which no gate of an honest idle signer stops them, and the store's seed is no defence against them. All T signers answer in every block, and a failed test identifies nobody. A request for a block of a ready pool that arrives out of order uses up the block, and a step of the pool taken out of turn ends the pool.
- *The bound form* prevents these losses to clones and repeats while a good party remains, that is, an honest party that is not hit. A party is *hit* if, by a clone, a restore or a repeat, its string of `name` or its first digest ever ends up in a second pool or run, even one in the same process.
  - The key is lost through any pool or key generation in which all honest parties are hit.
  - Clones push the bound's counts up without approval.
  - One fault in `answer`, at a clone or a repeat, exposes the party's share: [one flipped bit in c suffices](../../experiments/attacks-pingo/tests/bound_faults.rs)<sup>measured</sup>.
  - On a clone or a repeat, [one fault](../../experiments/attacks-pingo/tests/bound_faults.rs)<sup>measured</sup> in `commit` reveals the rest up to one real factor at each root. At a clone or a repeat, one fault in `score` yields a second score, and one in `prove` discloses the exclusive or of two different proofs.
  - With f cheaters, one fault in `start` or `coins` can leak bits of the coins and masks of a pool that still passes.

  Accordingly, a party whose process computes differently from its build, in any call, counts as corrupt. Nobody is identified by a false gate or pass. The theorem has a proof on paper. [It covers a key](../../../proofs/resets-glaze.md#12-the-game-and-the-theorem) provided that its key generation and each of its pools include an honest party whose bytes and state never have a second holder. [Lifts](../../../proofs/resets-lift-glaze.md) extend it to quantum queries and, by means of a guess, to later corruption, assuming the good party is never corrupted. [The theorem under adaptive corruption](../../../proofs/glaze-bound-late.md#3-the-full-form-under-falls) does without a guess in the default form. It holds for classical queries when no party is hit and the fresh bytes are uniform and unseen. The extension of the default form to clones and adaptive corruption together asks that each pool and the key generation include a good party that is never corrupted. It puts a factor for parties that are hit in key generation in place of the guess: at 17 of 25, [15.3 bits](../../../proofs/resets-lift-glaze.md#21-the-game-and-the-theorems) if 16 are hit and 20.3 if all but one are. It [holds with the counts of tries visible](../../../proofs/pingo-counts.md#1-the-model-and-the-theorems) at up to 0.42 bit more, and the code does reveal those counts.
- *Keys.* Ramp keys are the only keys built. The key follows from the stores of T' parties. With T' > f + 1, fewer stores can determine it (12 at 13 of 19, 15 at 17 of 25), and no claim is made for more than f corruptions.
  - *Spoiling a run.* During key generation, [one corrupt party can spoil a key undetected](../../experiments/attacks-pingo/) or retain a veto that test signatures do not show. Having seen the key, any party or the coordinator can abort a run.
  - *Repeats and recordings.* If every honest run repeats its bytes or is cloned, one corrupt party can plant its own key. A repeat at one party can leak verdicts of the key check. A lasting seed, with a recording of key generation, exposes most of a store.
  - *Stores.* A store is never repaired or migrated. `load` cannot tell how a record was formed, so a key whose contributions were bound by [a bare digest](../../../proofs/pingo-keys.md#4-proof-views-seeds-and-order) loads too. Neither the bound with no quantum database nor a theorem on the bound forms covers such a key. A store's tag has no key independent of the store, so a false store loads under the true name. It leaks nothing and halts each pool at the honest signers that hold true stores. For this reason the calling program takes a store only from the party's own run of key generation, which no call tests. Whoever can write to a store of secrets counts as corrupting its party: a false store can load, and blind writes paired with loads can read it, even when it carries a tag. Nobody else, then, may write to it.
  - *The cost of a guess.* In every form other than the default one, the bound under adaptive corruption loses a guess of the corrupt set: 20.8 bits at 17 of 25.
- *Tests.* Most tests, the demo above 13 parties and the benchmark's default at 17 of 25 use a dealt key checked on one signer set, and no theorem covers that. The features `dealer` (uncertified keys, dealt coins) and `lab` (cheating, dropped rules) exist for testing only.

  `dealer`, [glaze-keygen](../keygen) and [glaze-helped](../helped) each turn on the feature `parts`. In any build that includes such a crate, `parts` exposes:
  - the inner modules;
  - a store's seeds and shares;
  - the engine on any name;
  - constructors that check no certificate;
  - key generation in parts.

  These parts carry no round state, sign under any kid and build a plain store from a bound key's string. As a result, their caller is in charge of order, names, the did that a seed serves, forms and layouts. A signer's engine refuses a pool outside 1 to 2^16 attempts, and the name must hash the layout. `dealer` is enabled in every test, example and benchmark here. Tests of dishonest behaviour also enable `lab`, which changes code inside the steps. [Another crate](../../experiments/shared-without-dealer) runs key generation and signing in all three forms without enabling any feature, and in that build it tests refusals and altered messages.
- *Size and memory.*
  - *Seeds and loading.* Because seeds and streams grow as C(T - 1, f), the rows stop at 17 signers. A party needs 0.04 s at 7 of 10 to load a new signer set from its store, and up to 3 s at 13 of 19. At 17 of 25 this takes 113 s ([rows cpu-party-load](../../../benchmarks/designs/pingo.md)), with 23.5 MB of seeds and a peak of 43 MB ([runs/keys-load.txt](runs/keys-load.txt)). Key generation checks all active sets in one pass, using some 6.6 GB for one party at 17 of 25 ([run](runs/keycheck-memory.txt) of [`examples/keycheck.rs`](examples/keycheck.rs)).
  - *Key generation when memory is refused.* Under an address-space limit or strict overcommit, a run, a relay, `describe`, `load` and `Store::key` end with `Own` in two cases: an allocation larger than 110 kB is refused, or an allocation that scales with the key's seeds or groups is refused (`tests/memory_keys.rs`). Smaller allocations, for instance the sampler's work space or a group, have no fallback. A coordinator can steer a shortfall in them through the runs in flight. Such a shortfall can terminate the process without wiping anything, so memory must suffice for all of these runs. A container limit kills the process without wiping it.
  - *The engine.* At 5, 13 and 17 signers, the engine peaks at 0.14, 0.21 and 0.33 MB plus 27, 36 and 40 kB per attempt. Most of that peak is the vectors of the engine's check, and they are refused the same way as in key generation (`tests/memory.rs`). A shortfall elsewhere in signing, which a coordinator can steer, can end the process with nothing wiped.
  - *A ready pool.* A ready pool keeps:
    - 4 kB for each active signer of each turn that it uses (its points of kappa);
    - 13 to 14.5 kB, plus 128 to 256 bytes per attempt, for each own block;
    - about 16 kB per attempt for a committed block, 18 kB from Reveal on and 24 kB once scored, and up to 19.2 and 24.5 kB in a block of one attempt;
    - about 0.3 MB for a proved block, until Answer or close.

    Open blocks can therefore exceed the engine's peak: 60 MB against 4 MB for 200 blocks of one attempt at 5 of 7 ([run](runs/memory.txt) of [`examples/memory.rs`](examples/memory.rs), which also gives the sizes above). The product of the two bounds given to `Pool::name` bounds this memory.
  - *Stack.* Signing calls need around 290 KiB of stack, and key generation, `verify` and `load` need up to 750 KiB. Every step of a pool or of key generation wipes 256 KiB of stack, and `enrol`, `load` and `Store::key` wipe the same amount. After a step, `ct.sh` ([`examples/ct.rs`](examples/ct.rs)) finds no secret on the stack other than the caller's bytes, and it finds none after `close` or a drop, whose frees overwrite the top 512 bytes. Under `parts` the engine's own calls wipe 64 KiB, but key generation in parts leaves that to its caller.
- *Floating point.* Standard IEEE 754 doubles, without wider registers, propose most values of the public rotation and its matrix, and integer arithmetic resolves the close cases. Agreement of the bits, including under fused operations, [is proved on paper](../../../proofs/pingo-code-forms.md#5-twist-and-matrix-in-doubles)<sup>proof</sup> and is tested as well.
- *Timing.*
  - *Scope of the check.* In a run at 5 of 7 for each form, `ct.sh` finds no secret-dependent branch, address or integer division (`examples/ct.rs`). The finding applies to the paths taken in that run, built with `dealer` and not `lab`, on x86-64 and x86-64-v3 with `-x86-cmov-converter=false`, and on x86-64 without this flag at optimization levels 2, s and z. It takes products of 64 bits to run in fixed time. Checks for overflow stay in the build and [are counted apart](../../common/ct/README.md#limitations), and the theorems above exclude an overflow only on the calls and ranges that they name. That run creates a key, a pool and a signature. Next it exercises refusals of altered messages in key generation (plain and bound form), the engine, pools and blocks. It also covers a false string and false rests (plain form), and a signer with a moved kappa, which in the bound forms seals zeros. The refusals played from Toss onward use dealt coins. Beyond that, it exercises a key check that fails within key generation and a masked kappa too long for its message. It does not exercise a failed draw or a proof that is too long in the plain form.
  - *Timing leaks.* Timing exposes the counts of tries and the verdicts that the specification lists. Through timing, the ML-DSA-87 signer of key generation also leaks the hash of each rejected try and the group of tests that rejected it.
  - *Wiping.* Wiping is best effort, and the proof does not rely on it. A key puts each turn in a box so that no turn has uninitialized bytes (`tests/wiped_turns.rs`). The stages of a pool and of the engine, a proved block and a claim of the engine's check contain uninitialized bytes. These carry old stack contents until their boxes are freed and wiped whole (`memory::Wiped`, `tests/wiped_boxes.rs`, `wiped_claims.rs`). The list of a pool's blocks has such bytes too, and the pool wipes it (`tests/wiped_blocks.rs`). Padding outside these boxes, such as 7 bytes in a pool of the bound forms, can also carry old stack contents. A pick contains no uninitialized byte, and a block holds every pick in a box, so that a void attempt's slot leaves no room for kappa c (`tests/wiped_picks.rs`).

## See also

[Measured rows](../../../benchmarks/designs/pingo.md), [translation](../../../lean/ties/Rust/Pingo), [refinement proofs](../../../lean/ties/Refine/Pingo).
