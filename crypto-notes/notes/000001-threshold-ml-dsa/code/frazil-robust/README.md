# frazil-robust

## Overview

This crate is an implementation of Robust Frazil ([page](../../ideas/test-hidden/frazil-robust.md), [proof](../../proofs/frazil-robust.md), [specification](../../specs/frazil-robust.md)). The preprocessing is run by any 2f + 1 or more of a group's 3f + 1 key holders, and these are the *preparers*. Once the message is known, any 2f + 1 of the preparers can produce in three rounds a standard ML-DSA-65 signature, valid under unmodified FIPS 204. If the coordinator is honest and the links are timely, signing proceeds even when f of the holders cheat. A holder whose lie is detected is *named*. A silent holder is *late*.

This is achieved with two checks:

- **Before the message.** With a hash, each member commits to its part of a commitment. By default one attempt of each batch is opened and audited, and that number can be raised to at most eight.
- **After the message.** Every key in a chain has a short hash, known as its *tag*. A mismatched tag triggers a dispute. During the dispute every signer submits an *account*, and the holders test it using their shares.

The tables, key generation and the chain are the same as in [Frazil](../frazil/README.md). Batches run on [the seed engine](../seed-engine/README.md), with the engine's `firm` feature.

## Assumptions

Its assumptions are Frazil's, with ML-DSA-87 added for claims. Cheaters can be named, and [progress](../../proofs/frazil-robust-progress.md#1-the-model) made, only with an honest coordinator, timely links and the approval of every honest signer. The proof of progress also posits a start at which honest holders have taken all letters and none is named or has more than 180 stays in the queue ((O1) to (O3) there). It further posits (C5), a premise on the coordinator's books that has not been proved of the crate. Besides inheriting [Frazil's duties](../frazil/README.md#assumptions) on key generation, reports and stores, the caller has the duties below.

- **Key for claims.** Draw the seed of the key for claims (`key_for_claims`) for one set-up and one ML-KEM key, while the holder keeps that ML-KEM key's seed. Draw it uniformly and apart from all other keys, use it nowhere but at the place of that key, and sign nothing else with it. Keep it as secret as a share: f cheaters who hold that seed [can compute the key](../experiments/attacks-frazil/plays/robust-claims-seed.out). When the holder leaves the set-up or retires that ML-KEM key, erase that seed and all copies of it as the first part of that act ([the rules](../../proofs/frazil-robust-committees.md#7-what-the-rules-are-for-and-limits), [erasure](../../specs/definitions.md#erasure)). That act also ends any running `Party` of the holder (a `Party` holds the expanded key for claims, the seeds and the share). A start that finds the act half done [completes it](../../specs/definitions.md#whole-steps).
- **Set-up.** The ML-KEM keys and the keys for claims of all holders must come from an authentic source. Start the set-up through `Holders::set_up` and key generation through `Holders::generate`, which test the holder's own key for claims. The engine's call for the set-up [tests no key for claims](tests/committees.rs), and with neither test a stranger's key in the list [gives the key to f cheaters](../../proofs/frazil-robust-committees.md#7-what-the-rules-are-for-and-limits). Dedicate one set-up to one key. Limit how many set-ups and key generations occur, and how many keys for claims a host draws, by a stored count raised at each draw.
- **Reports.** Send `Party::report` from a `Party` constructed out of the stored forms, as those forms read back. A coordinator or judge must take the group, the terms and `Holders` from the reports of all holders and from its own record, and never from data that accompanies a certificate.
- **Links.** Accept *letters* (the protocol data that a coordinator sends to holders) from just one coordinator, over a link that delivers every letter, in order. Under a key that is new to each new `Party` or `Coordinator`, authenticate the sender, the sequence number and the bytes, and for an answer also the hash of the letter that it answers. A letter or answer from any other source [can cause an honest holder to be named](../experiments/attacks-frazil/plays/robust-links.out). Whenever the coordinator changes or restarts, call `discard` at every party as that party switches to the new key. Because `Coordinator::discard` sends holders nothing, after calling it, take new link keys as well. Every party must have called `discard` by the time its first letter under the new key arrives. Otherwise a holder that is still keeping 64 batches refuses every further batch and counts as late. `Party::discard` goes with a new key because, once it has run, old numbers are accepted again.
- **Approvals.** Every `Approval` is made by the caller itself, from the group of the share whose own report names the key, profile and holders for which it approves ([the engine's rule](../../specs/seed-engine.md#7-set-up)). An approval is for one list and no other, because a `List` does not name its message. An approval names no signers, so approvals for one message pool over sets. A caller that approves one set of signers hands in the approval only with a letter in which each `List` names that set ([levels](../../proofs/frazil-robust-committees.md#6-levels)). Place a limit on how many approvals are made for one message. Keep the next approval ready whenever a list is open. After a release that `Verify` refuses ([about 3 in 100](../../benchmarks/designs/frazil-robust.md), and more with false noise), and after every list that ends without a signature, the next `List` follows without delay. Because signers that refuse the next list are late, hitting the bound exhausts the supply.
- **Fresh randomness.** `Party::new` and `Coordinator::new` must get fresh uniform bytes on each call, bytes that no other call uses, and these bytes must be erased after the call. All salts and coins are derived from them. If the caller's source may repeat, the caller can write a count into eight of the 64 bytes of `Party::new`. That count begins at 1, is common to all processes of the holder, is never set back by a restore and is durably increased before the bytes are used. A failed read stops the start, and such bytes count as known (below). If bytes repeat at a party, f cheaters [obtain the key](../experiments/attacks-frazil/plays/robust-bare-points.out) after one release and one more approval (3 of 4, 5 of 7). Once the key is established, known bytes of `Party::new` that never repeat and are not all zero [only add a term for ML-DSA-87](../../proofs/frazil-robust-adaptive-specified.md#1-results) to the bounds on the specification. The result is for classical queries. It holds while the seeds of the keys for claims and of the ML-KEM keys, and the bytes of set-up and key generation, remain secret. Knowing the bytes of `Coordinator::new` means knowing the audited sets.
- **Counts of set-ups.** The caller must cap the counts of set-ups and of key generations, as [the engine](../seed-engine/README.md#assumptions) and Frazil both stipulate. Raise those counts before a salt leaves ([one bit is lost whenever the number of key generations doubles](../../proofs/frazil-robust-adaptive-specified.md#4-proof-of-theorem-1)). These counts, and those in the next item, are common to all processes of the holder and are never set back by a restore. A count that is missing or torn stops the steps it caps.
- **Counts.** Across all restarts, the attempts that a holder joins under one key must not exceed 2^64, and neither may the batches it joins. The parts of kind 13 or higher that a holder takes under one key, refused ones included, must also stay within 2^64 across all restarts ([on AES streams they contribute hidden keys](../../proofs/frazil-robust-streams.md#1-the-theorem)). Rate-limit batches and these parts too, because neither needs an approval. `Party::used` counts them only from the start of a `Party`, and the count begins anew with every new `Party`.
- **One build.** Throughout a key's life, use the same build of the circuits at the coordinator and at every holder ([the rule on builds](../../specs/definitions.md)). A holder whose build differs only in the numbering of wires [is late, or is named](../experiments/attacks-frazil/plays/robust-numbers.out) in a search without a certificate. Its lateness can spare a liar from being named. Any other difference in a holder's build [can make that holder reveal the key](../experiments/attacks-frazil/plays/robust-other-build.out).
- **Storage.** Never copy or restore a `Party`. Keep `Share`, `Keys` and the seed secret and authenticated: the digests of `Share` and `Keys` catch a torn write but not a forgery. Write the seed for claims to the store before its key leaves. It has no digest, and a torn one is found by the test of the own key. Let nothing else write to the store. A forged store can load, and blind writes combined with loads can read the store, also under a tag.
- **Timers.** Drive `Party::abandon`, `withdraw` and `forget` from timers. Give each call a mark: the count of batches or of lists in `Party::used`, read from this `Party` after the answer to `Join` or `List`. Every timer must run longer than all rounds of its batch or list at the slowest pace the deadlines allow, counting audits, accounts, searches, disputes and the final letters. Do not let an approval lapse before the pass is shown, and call `withdraw` when taking one back. A call of `withdraw` or `forget` for a list is also that call for all older lists, so let the timers of lists end in the order of their lists.
- **Coordinator.** A caller running the coordinator must:
  - begin only on a message already approved by the signers, because f + 1 late holders exhaust the supply;
  - include every holder in `Choice::preparers`, because with 2f + 1 preparers one silence likewise exhausts the supply ([the duties](../../proofs/frazil-robust-progress.md#1-the-model));
  - call `prepare` whenever `Empty` arrives, with fewer than 64 batches in supply;
  - send at once the letters of every `Turn`, and those of `Signed` and `Deliver` in the same way;
  - after `Signed`, call `resume` for the certificates that are due, index certificates by kid, and after a restart give them to `Coordinator::name`;
  - call `Coordinator::relink` for every new `Party` of a holder immediately after the link has answered a fresh value sent by the coordinator, and never sooner, since the network could otherwise make an honest holder late. If open work has refused the call, repeat it before the next `prepare`, `begin` or `resume`. Until this `Coordinator` has formed a letter for the holder, whether that letter was delivered or not, the call has no effect. For that reason, wait at launch for these answers, up to a deadline, before the first `prepare`: f + 1 later calls use up the first batch and leave f honest holders late;
  - leave out missing or refused answers, and when the protocol has stopped, hunt for the fault.

## Running

```
cargo run --release -p frazil-robust --example demo
cargo test -p frazil-robust --features lab
cargo bench -p frazil-robust --bench rows -- quick
cargo run --release -p frazil-robust --features lab --example trials -- 1 0
```

Taken in order, the four commands

1. run a demonstration;
2. run the tests;
3. benchmark the rows in a quick pass;
4. measure what each kind of dispute costs, here for f = 1 with no holder left out.

`instruction`, a default feature, uses the processor's carry-less multiplication. The engine's features `firm` and `sealed` are enabled, as are Frazil's `inner`, `levers`, `parts` and `sealed`. `lab` lets tests leave rules out, and adds hooks for cheaters and a trusted party instead of batches. That party, found in [src/ideal.rs](src/ideal.rs), draws its nonces and coins over the integers with the calls of Frazil's trusted party. `lab` also has sums reduced after two sets rather than 16,384. A holder first goes over this count with 19 holders, where only the benchmark runs batches. A unit test exercises full spans on the largest words.

## Correspondence with the specification

| Step of the specification | Code |
|-|-|
| Profiles and keys (section 1) | Profile::robust, Holders, keygen |
| Classes, accounts and dead batches (sections 2 to 4) | seed_engine::firm, dead |
| Ahead of the message (section 5) | ahead (a preparer), watch (the coordinator), batch, draw, commit, audit |
| After the message (section 6) | Party::answer, list, story (the public view of a list), letter, stock |
| Cases (section 7) | case, rebuild |
| The coordinator (section 8) | coordinator, certificate |

## Verification

[Theorems in Lean](../../lean/ties/Refine/FrazilRobust) prove that the translated code computes a Lean form of the specification. These are refinement proofs from code to model, relating single calls to the specification. They prove no security in any game, carry no bound, exhibit no honest run that ends in a signature, and show neither that a liar is named nor that only liars are named.

**Scope.** The proofs hold for 64-bit words, and for keys on all sets without a seal. Neither `lab` nor `instruction` is enabled in the covered build, so the proofs do not extend to the default build.

**Limits.** Nothing in the proofs shows that a batch passes, that the parties and the coordinator are consistent with each other, or that an honest account is cleared. On the Lean form, [`Main.summed`](../../lean/ties/Refine/FrazilRobust/MainNamed.lean "Refine.FrazilRobust.Main.summed") shows that for T honest signers whose keys come from one set-up and one view, if batches share numbers and bits, the pads cancel and the messages add up to the sums of section 6 of the specification. The coordinator's reading of the sums is not joined. By [`Main.named`](../../lean/ties/Refine/FrazilRobust/MainNamed.lean "Refine.FrazilRobust.Main.named"), the digest of a list names its view except when two hashed strings collide. The proof that a party enters a batch assumes that, for each seed and group, some fresh bytes, their digest and the signer's first draw are not all zero. This has not been proved of the hashes, nor is a witness for it given.

**Trusted base.** Claims about the code assume:

- states that fit;
- AES and ML-KEM as external calls that compute some functions;
- ML-DSA at the loop bounds in the crate mldsa;
- counters that do not overflow;
- streams that contain enough good strings, which for the hashes is unproved.

Outside the proofs are:

- the compiler and the translators;
- the models of the Rust standard library;
- the engine's ext.rs, its feature `whitened`, and its eight lanes;
- the stack, and whether allocation succeeds;
- timing and wiping.

Each change marked `kill` in [mutants.tsv](mutants.tsv) breaks a proof. The changes marked `pass` break no proof, and one of them leaves the translation as it was.

| Theorem | What it covers |
|---|---|
| Main.forming, values | letters, sources, memory and holders; the points that a party draws for attempts and kits; Commit; the audit; descriptions; the program of the run for u, and that of a batch around Builder::lifted and Builder::kits. No theorem states the circuits of Builder::lifted and Builder::kits |
| Main.telling | views of lists, certificates, and the rows of each case at a holder and at the coordinator, on what the engine returns |
| Main.parties, coordinators | all calls of a party and of the coordinator (the latter on rounds of answers under 2^40 bytes, with less than this waiting to be sent, and its new on valid terms, keys for claims under 2^50 bytes and a group as decode gives it), with reply, refusal and new state, where the engine returns values of the stated shapes, names of batches do not clash, no last digest is zero and the batch in work of a party holds as many drawn kits as its order names when a slot covers its kits and at ready; held lists are read without chain, points, numbers, picks and the reply to a first Step that was refused, and an ended batch by its source and last digest |
| Main.returning, at the coordinator with Main.coordinators | from new on, with a share and keys in shape and a group as decode gives it, no call panics on letters or rounds of answers under 2^40 bytes, provided that streams are dense and hold enough numbers for shifts and audited sets (not proved of the hashes; by [a heuristic count](../../lean/ties/Refine/FrazilRobust/Statement/Safe.lean) audited sets have far less room), that alignment returns, that each 256 uses of the key for claims give a signature (no witness), that names of batches do not clash, that no last digest of a locked batch is zero and that counts and lengths stay under their caps (a party makes under 2^32 calls). No reached run for u, drawn audited set, list or pass is shown. Of set-up and key generation it shows that the first calls return |
| Main.rules | on the Lean form: a list needs an approval that the caller makes; while no last digest of a batch comes twice, a coin serves one list, a kit one Mask and a position one body (an attempt whose body went out may be listed again, so that the secrecy of its key, which is not claimed, guards its nonce; two batches on one source, and restarts, lie outside); parts of the kinds 9 to 16 on a held list free nothing; a given signature passes Verify on the message in work if all lists are on it, which Main.returning shows under its premises; and, under the same premise, names stay over a round and at most f holders are named |
| Main.modelled, met, staged | the level, the chains of the noise, the digits and sums of Commit, the points of (Z2), the sums of (Z1) and the queue are those of the proof's model, each as a single formula; each row has states that fit, which past Join are not shown reached; the premises on streams, on signatures and on a first draw that is not all zero have no witness |

The premises on streams amount to this: the model picks the first good string of an endless stream, so nothing bounds the steps of its draws for shifts and audited sets. The engine's Lean form takes pads from the first 2^56 bytes of a stream. *dense* is the condition that a good string lies within 1,024 bytes of each place below 2^56. Where that condition fails, the claims made under it say nothing ([dense streams](../../lean/BOUNDS.md#s17), [draws](../../lean/BOUNDS.md#s49), [shifts and audited sets](../../lean/BOUNDS.md#s51), [the engine's draws](../../lean/BOUNDS.md#s57)). The code and the Lean form both read each challenge from the first 256 bytes of its stream ([sampler](../../lean/BOUNDS.md#s4)). Main.returning presumes that the key for claims yields a signature within each 256 uses, with the uses counted in 64 bits ([claims](../../lean/BOUNDS.md#s58)).

### Tests

The tests cover the following.

- **Honest runs.** Real batches sign among 4, 7 and 10 holders, whether every holder prepares or fewer do, and are checked under three standard verifiers. In runs of 4 and 7 holders, nonces and the arcs of kits agree with their values as computed in the clear. On the wide part, the spread of Commit's noise lies between half a step and four steps of its grid; the expected spread is 2.3 to 2.8. For the narrow part, only upper bounds on the noise are checked. The test vectors are values and digests computed by this code.
- **Lying holders.** Lies are tested from one or two holders, and from three at a refused release. After these lies, only liars end up named or late, and signing proceeds after the message. The lies are these:
  - bits flipped in the rounds of a batch and its run;
  - false points and keys, roots, openings, sums, terms, tags, pads, responses, sketches, accounts and values, across all forms of certificate.

  For the cases of section 8, a liar is named even when another holder also stays silent or truncates its message.
- **Refusals and mutants.** Every refusal is paired with a counterpart that passes. [The listed changes to this code](tests/mutants.tsv) each make a test fail.
- **Rules of the proof.** These attacks from Table 5 of the proof succeed once their rule is disabled, most of them on the trusted party of `lab`:
  - the audited set in the chain (on real batches an attempt is both audited and signed, revealing c s1);
  - the root of Commits;
  - an opened r;
  - term keys (the cheater is not named);
  - known late bytes;
  - the showing in (D1) with one answer, and the constant;
  - the showing for (Z2), and a sent body in (Z2);
  - held lists;
  - height and view in sketches.

  These attacks also succeed with their rule disabled:
  - a run whose tally is not tested, or not tested against its root;
  - a Show with a false key (Reclaim in the proof);
  - a freed kit;
  - a false coin or number;
  - a signer who is not among the preparers;
  - (Z1) without a showing, and known bytes of (Z1).

  Some cases cannot be written in the letter format: a negative count or position, an item of another kind, another shape of w, an audited set of another batch, and a call in the audit for one chosen key. Not every attack of Table 5 has a test.
- **Seed for claims.** In a group of 4 holders with one cheater, the seed for claims of an honest holder names another honest holder in a certificate ([test](tests/committees.rs)). The first `List` of a letter consumes the approval, and a holder searches for a key belonging to it only at its own place.
- **Lying coordinator.** A coordinator sending random letters never gets any attempt opened under two challenges. [Campaigns](tests/hostile.rs) of modified letters and answers stop after 20 seconds, so a default run tries a small sample of their cases and prints how many (`HOSTILE_SECONDS=0` runs all).
- **Constant time.** On x86-64 and x86-64-v3, ct.sh finds no branch, index or division on a holder's secret. The result holds at 3 of 4 and, for a batch with folds and a dispute, at 5 of 7. The check passes in two other configurations as well:
  - Under `lab` (`CT_EXAMPLE=signed CT_FEATURES=lab`), on the steps after signed lies: single keys, points of pairs and keys, certificates, and accounts on (Z1) and on rows of a dead batch, with folds as well.
  - Under `CT_EXAMPLE=folds`, on the search in a dead batch with folds and on accounts on the run for u.

  ct.sh runs dead batches with folds only among three of four holders, on one slot. The check handles the coordinator's coins as secret. Whatever the coordinator draws from them is declassified in the step that sends it; for the audited set, that is every byte the draw reads.

## Limits

### Batches

A batch of 35 or 36 attempts lasts 70 rounds when all holders prepare and 84 when fewer do ([rows](../../benchmarks/designs/frazil-robust.md)). Short circuits bring these figures to 23 and 37, or one more if a slot holds many items ([count](../../proofs/frazil-robust.md#7-what-it-costs)). The batch is lost if any preparer is late. A holder that is late or named is struck from all items in supply.

### Cost of disputes

The coordinator sets the batch size, with a cap of 128 attempts and 512 kits. Peak heap at the preparer is listed below ([runs](../experiments/party-heap/runs/frazil-robust.txt)). Each range ends at the value for a batch in which 2f + 1 holders prepare:

| setting | peak heap | between rounds |
|-|-|-|
| 35 or 36 attempts, with folds, 4 to 19 holders | 0.41 to 0.53 GB | 0.35 to 0.43 GB |
| 128 attempts with 512 kits, with folds, 4 and 13 holders | 1.4 to 1.8 GB | 1.2 to 1.4 GB |
| 36 attempts, no folds, 4 holders | 51 MB | |

A flip of one bit starts accounts on the run for u. At 35 or 36 attempts, a holder spends this on them:

| holders | time | memory |
|-|-|-|
| 4 | 1 s | 0.18 GB |
| 16 | 15 s | 0.59 GB |
| 19 | 35 s | 0.63 GB |

In these runs all holders prepare. Times are those of the busiest holder, from one run apiece ([runs](../experiments/party-heap/runs/frazil-robust.txt), [rows](../../benchmarks/designs/frazil-robust.md)). When f holders are left out, memory is 0.16 GB among 4 and 0.18 GB among 16.

A holder cannot refuse a case until it has rebuilt it, so the caller bounds the parts that it serves. Among 16 holders and on 128 attempts, a case forged with one false tail ties up 0.17 to 0.30 GB at the holder, which refuses it. With f signed tails the case ties up as much as 0.38 GB, and the holder answers it ([runs](../experiments/party-heap/runs/frazil-robust.txt)).

Up to 32 questions are allowed on a dead batch with folds, and their costs are these:

| attempts | added by a question | peak over questions in a row | held between questions |
|-|-|-|-|
| 36 | up to 0.55 GB | 0.9 GB | 0.35 GB |
| 128 | up to 1.6 GB | 1.8 GB | 0.77 GB |

They come from runs [measured](../experiments/party-heap/runs/frazil-robust.txt) on the test in the ring over 2^22, among 4 holders of which three prepare.

### Identification of cheaters

Until an audit reaches it, a cheater can go on making signatures fail. Holders record no names: a named cheater stays one of the f for the key's lifetime, and holders go on serving it. Uncertified names lapse with their coordinator, and a naming does not renew anything.

### Certificates

Anyone who reads a certificate on a pair or on a key learns the long-term key concerned. A certificate on a pair tells the reader the hash of the message too.

### Faults

Faults at honest holders count as lies. In the tests ([values](tests/inquests.rs), [sketches](tests/cheaters.rs)), one flipped bit in a kept key for pads or covers, or in a seed, opens no long-term key. The holder detects it before signing a value or a sketch of this key, and is late. A fault after these tests, or a repeated one, can open the long-term key concerned. Among 4 holders, the signing key then falls to one cheater working with the coordinator. For f > 1, it is not shown that one opened pair yields the key.

### Wire numbering

The code is the sole authority on how the wires in a search are numbered, sums among them included, so all parties must run one build. If a holder's build numbers a wire differently (tests/cases.rs, vectors/lanes.txt), that holder refuses cases on the wire. For naming and for progress alike, it is one of the f.

### Restarts

Memory is the only place the signer's records and held lists are kept, so a restart spends all items. When a holder restarts, the batch in progress can be lost, as can one list of the message in progress, even a later list. Managing links, their keys and calls to `relink` falls to the caller. With no call of `relink`, the coordinator learns of a restart from a missing or refused answer, which can cost a later batch or list and strikes the holder from newer items too. A party is capped at 64 batches and 64 lists. Items left over stay with their batch until `discard`.

### Coordinator

The coordinator runs one batch, list or dispute at a time.

If the coordinator cannot form the case of one prover, the batch or list ends and these accounts name nobody. Two kinds of account still count: malformed ones that come with missing, malformed or differing sketches, and those of other provers on the run for u.

If the coordinator is unable to continue the search in a dead batch, that batch ends with nobody named or late. If at most f holders are faulty and streams come from Keccak, neither end is reached except with probability about Q 2^-127 at Q classical hash calls (the [proof](../../proofs/frazil-robust-disputes.md) treats the specification, and tests/bounds.rs gives the sizes). Here a holder counts as faulty if it restarts, opens a new link, takes a letter or answers late, lets a timer end early, refuses a part by its rate of service or numbers wires otherwise. For AES, one step of this proof is conditional on an assumption about the cipher.

### Key generation

All holders must take part in key generation, which names nobody. Keys on whitened streams from the engine are not accepted. The limits Frazil sets on keys, seeds and stores apply.

### No sealed form

A sealed form of Robust Frazil does not exist in the specification, the proofs or the code. In its absence, one copied party or one repeated draw costs what [the tables of attacks](../../security/randomness-seeds.md#other-forms) list. Whitened streams and naming during key generation are missing from the specification and the code.

### Dense streams in the no-panic theorem

`Main.returning` has the hypothesis that streams are dense, one that a random oracle does not satisfy. The theorem concerns the code under that hypothesis and makes no claim about the hashes.

### Stack and side channels

Wiping is a best effort, and a call devotes 512 KiB of stack to it. [A test on Linux](tests/leftover.rs) reads the stack after `key_for_claims`, `Holders::set_up` and `generate`, `Party::new`, the timers and the answers, in honest runs and in runs with four lies. Which strings a sampler rejected is visible in the timing.

Benchmark results appear in [the measured rows](../../benchmarks/designs/frazil-robust.md).
