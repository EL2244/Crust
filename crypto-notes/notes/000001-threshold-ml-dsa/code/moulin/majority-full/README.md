# moulin-majority-full

The crate provides majority Moulin: a threshold signer for ML-DSA-65 where any t of n parties can sign (3 ≤ t ≤ n ≤ 128). Its setting is a corrupt coordinator together with at most f = ⌊(t − 1)/2⌋ corrupt parties. It takes care of dealerless key generation, plain and packed preprocessing, signing, resharing, identification of cheaters, approvals and key files. The definition of the protocol is spread across [the specification](../../../specs/moulin-majority.md), [its packed form](../../../specs/moulin-packed.md), [the signing layer](../../../specs/moulin-signing.md) and [the appendix on bytes](../../../specs/moulin-majority-bytes.md).

Keys have the FIPS 204 distribution, except that two tests reject [around 4%](../../calc/moulin/keys.py) of them. A rejected key makes its key generation end with `KeyRefused`, and the generation begins again under a new approval.

A Lean proof shows that the translation of this crate's code conforms to the byte-level game of `lean/MoulinMajority`. That game models the protocol but not its sealed layer. It draws whole matrices, and the proof places each entry in the first 1,344 bytes of its stream. [A second formulation](../../../lean/ties/Refine/MoulinMajorityFull/Stock/Main.lean "Refine.MoulinMajorityFull.Stock.bound_signer_streams") draws these bytes uniformly and treats a stream that runs out as a win, at a cost of 30/2^1144. SampleInBall reads 256 bytes in the game but keeps reading past them in the crate ([bound](../../../lean/BOUNDS.md#s3)). The bounds cover the case of a call that hits a hash value on which these bytes run out, and the claims about one call at a time assume that the bytes suffice. The [claim about one draw](../../../lean/ties/Refine/MoulinMajorityFull/Main/Base.lean "Refine.MoulinMajorityFull.Base.claims") of the sort ExpandA makes assumes that a value is produced within the first `usize::MAX` samples, which is as far as its counter in `src/hash.rs` can go ([bound](../../../lean/BOUNDS.md#s26)). [Verification](#verification) describes the limits within which the proof holds.

## Relation to moulin/majority

[moulin/majority](../majority) is the crate meant for reading and adapting. Its structure matches the specification section by section, and it implements the sealed layer of section 15, whose purpose is protection against repeated random sources and cloned processes. Approvals, the signer's records and storage are left to the caller, and the crate's module `host` takes on part of that work. The crate for helped Moulin is built on moulin/majority.

This crate, a second and larger library, shares none of its protocol code with moulin/majority. Approvals are part of it; the sealed layer is not. Its messages are the ones moulin-majority sends with the layer disabled, and for that reason `tests/interop.rs` runs parties of both crates together.

## Running and testing

    cargo run --release -p moulin-majority-full --example demo
    cargo test -p moulin-majority-full
    cargo bench -p moulin-majority-full --bench rows -- 17-of-25
    bash ct.sh moulin-majority-full

The type `signer::Signer` represents a party, and `signer::Session` a run at the coordinator. Input and output are bytes for both. The caller carries messages, looks after storage and supplies random bytes. `tests/support/mod.rs` is a caller that runs in memory. It does not keep a `Plan`, nor does it forward a complaint on a last reply to `ReadyBatch::complaint`.

A new key first signs its own report, and the resulting signature is the key's certificate. Parties approve messages only under a key that has been certified. Every new key, and every key that has been moved, needs one extra signature for this. The benchmark includes the new key's signature in rows set apart for it, and again in the rows for a first signature. The resharing rows do not include the signature of the moved key, whose cost is roughly the same. The reports parties send to one another and to users are in none of the rows. The storage row also takes in the key file and the three values of `Kept`, which an approval reads (16.1 kB at 3 of 5, 165 kB at 67 of 100). The messages signed are pairwise distinct, and `Signer::approve` counts as online work (`tests/counts.rs`). The benchmark's seeds are repeatable. There is no row for 2 of 3, which t ≥ 3 rules out, and packing starts at f = 3.

FIPS 204 verifiers, unmodified, check the signatures. The regression vectors in `vectors/runs.txt` are this code's output on fixed tapes.

`tests/interop.rs` runs parties of [moulin/majority](../majority) in honest runs of each kind; in a failing batch, these parties disclose or complain.

`tests/approvals.rs` exercises what binds an approval and what binds trust in a key. It further checks that SHA3-512, cSHAKE256 and KMACXOF256 produce the same output as the versions in [mldsa](../../common/mldsa), which are consistent with NIST's samples, and that both SHAKE functions produce the same output as their counterparts in the crate `shake`.

`tests/hostile.rs` tampers with messages one by one, both in honest runs of each kind and in the disclosures and a complaint of a run with a cheater. By default a small sample of the honest runs is tried, and `HOSTILE_SECONDS` enlarges it. In none of the alterations does the test see a panic or a false signature. In runs with a cheater, every name or pair the test identifies contains the cheater or the sender of the altered message.

## Code map

The table below lists each step of the specification beside the Rust modules that implement it and their Lean translations.

| Step of the specification | Code under `src` | Lean, translated |
|-|-|-|
| rounds, tags, pads, run keys (section 2) | `link`, `wire`, `rounds`, `quorum`, `task`, `hash` | `Link`, `LinkReceived`, `Wire`, `Rounds`, `Quorum`, `Task`, `Hash` |
| pairwise keys | `key/kem_exchange` | `KeyKemExchange` |
| OpenShort, OpenLong | `open`, `shamir` | `Open`, `Shamir` |
| Deal, Reveal, Mul, Sign, Less (section 3) | `engine/deal`, `dealt`, `program`, `prep`, `circuit` | `EngineDeal`, `Dealt`, `Program`, `Prep`, `Circuit` |
| the check and the commit point (4, 5) | `engine/check`, `ring`, `Link::commit` | `EngineCheck`, `Link` |
| key generation (6) | `key`, `moved`, `key_share` | `Key`, `Moved`, `KeyShare` |
| a batch, rounding and audit (7) | `batch`, `audit`, `lift`, `engine/gauss`, `hadamard`, `dist` | `Batch`, `Audit`, `Lift`, `EngineGauss*`, `Hadamard`, `Dist` |
| a packed batch | `packed/*` | `Packed*`, `Batch` |
| the online phase (8) | `signing`, `pick`, `statistic`, `fips` | `Signing`, `Pick`, `Statistic`, `Fips` |
| tracing and the next set (9, 10) | `replay`, `identify`, `plan` | `Replay`, `Identify`, `Plan` |
| resharing (11) | `resharing` | `Resharing`, `ResharingApproval` |
| a party's and the coordinator's calls | `participant`, `coordinator`, `signer` | `Participant*`, `Coordinator*`, `Signer*` |
| fields, transforms and parameters | `field`, `ntt`, `params` | `Field`, `Ntt`, `Params` |
| secrets, guards and errors | `secret`, `guard`, `error` | `Secret`, `Error` |

The Lean column names modules that `code/translate.sh` generates under `Rust.MoulinMajorityFull.Funs`. The Keccak code of `hash` is located in `Rust.MoulinMajorityFullHash`, and `ring` in `Rust.MoulinMajorityFullRing`. The proof works on these files without modification. This is why the crate implements the SHA-3 functions itself (`hash`), includes parts of FIPS 204 (`fips`), and calls ML-KEM directly.

The next table pairs the code's terms with the corresponding terms of the specification.

| Code | Specification |
|-|-|
| participant, signer; relay, session | party; a run at the coordinator |
| committee; key share, origin | description; stored share, name of the old sharing |
| host key; host seed | encapsulation key; ML-KEM key and hedge |
| signing session; opening | online phase; the coordinator's first message in it |
| place; old, rounders, signers | rank in a run; S, rounding parties, W |
| plain, kept values; points | working, output values; shares |
| `Kp`, `Kq`, `Lp`, `Lq`; `g` | E, E_q, E′, E′_q; XOF |
| `r_0`, `r_1`, `r_2`; `k1`, `k2`; gate | γ_c, γ′_c, γ″_c; M₁, M₂; step 6 of the check |
| candidate | rounding pair (in `audit`, `batch`), or mask candidate |
| `omega`, `qm`, `tz`, `gm`; wide, moved | sd, κ, t̃, Γ; the integers wm and wb, the conversion |
| load; `gv`, `acc`; hot | the key's entry; v, b; cell bits |
| misfit; plan, pick, queue | inconsistent list; the state of section 10, Choose, Late |
| holding, certificate; vouch | the key file's message, its signature; approve that message |
| word | the hash that operators compare before a resharing |
| hash labels `cohort`, `record`, `locked` | description, stored share, the echo committed |

Three terms occur in the crate and nowhere in the specification. A *title* is the name for a key's use over its entire lifetime. A *label* tells committees apart and fixes an order among them. `Kept` stores the three values an approver trusts.

## Assumptions and obligations of the caller

In the proofs, corruption is static and committees are fixed before the game starts. These are the assumptions behind the security claims:

- MLWE and SelfTargetMSIS at the parameter set of ML-DSA-65;
- ML-KEM-1024, with its decryption-failure rate and its rate of equal ciphertexts;
- SHAKE256, ExpandA, SHA3-512, cSHAKE256 and KMACXOF256, modelled as independent random oracles, none of which ML-KEM calls.

A new party joins no key other than one that the host of an honest party stores.

Each party's host (the machine and calling program that run it) is bound by ten obligations, set out below. None of them is checked by any call.

1. **Approvals.** Operators supply committees, keys, titles, messages and the word of a resharing over channels that authenticate the sender and bypass the coordinator. [Rules H1 and H2](../../../proofs/moulin-majority-hosts.md#1-the-game-with-hosts) state what such channels depend on: a stateless signature scheme that stays unforgeable when the adversary fixes the coins of each signature, and one durable sequence of numbers for each opening. Reports reach users in the same way.
2. **Random bytes.** Bytes from the source are fresh, secret and uniform. The source never repeats, and it signals every failure. Host seeds are raw bytes of the source, so they must be independent of each later state of the source and of each state that was read or set earlier.
3. **Starting count.** The final argument to `Signer::new` is greater than any draw count used by an earlier process on the same seed. The start time in nanoseconds is a suitable value if the clock is never set back. None of the bounds depends on this obligation or on what a draw is for, since the proofs take the bytes at every call to be fresh.
4. **Single process.** No process is ever cloned, restored or resumed twice. Following a panic, the caller drops the `Signer`. The proofs assume that each process has one `Signer`.
5. **Storage.**
   - Every party has a disk to itself, which no one else reads or writes. This is necessary because the closing hash is unkeyed and a write counts as a corruption.
   - Writes are durable and all-or-nothing, and none of them replaces a file. Before writing a share, the caller makes a durable note of all the space the write will occupy, at the place where the tests for a share look (`Disk::lacks` and `Disk::read`). The note is written and removed whole or not at all. The caller removes it only after that space has been durably cleared, assigns the space to nothing else until the removal of the note is durable, and treats a note that has no complete share as a damaged share (section 11, rule S0). `Disk::lacks` returns true only on a read that succeeds and shows neither bytes nor a note under the name. `Disk::create` refuses a name that is taken, and returns true only once the bytes and the name are durable and have been read back.
   - A second file of 65 bytes, the same at all parties, holds the signer's record of a sharing. No one writes or copies it by hand.
   - The caller never erases a stored share, damaged or whole. After a failed write the party does not run again until its disk has been checked (`Disk::create`).
   - Older copies are never restored.
   - The proofs further assume that all reads succeed.
6. **Committees.**
   - Every committee gets new host seeds. A member who stays through a resharing runs a second `Signer` on a new seed, in a process and on a disk of its own.
   - A committee's order number (the first 8 bytes of its label) is greater than the order number of any committee ever approved for the key. In calls, the order number is compared with that of the old committee only, and no verdict in the proofs reads the order. One false number near the top bars each operator that accepts it from later moves, unless operators keep [the rules on numbers](../../../specs/moulin-majority.md#keeping-a-key-movable) in place of this duty.
   - No committee places the host key of an honest party at the position of a corrupt party. Calls leave this unchecked, apart from checking that the two committees of a move list no common key.
   - The caller tests that the key of its seed stands at the agreed index, since key generation and resharing take the index at which that key stands in the committee.
   - Operators give old shares the same protection as new ones.
   - No share, pairwise key or host key is reused by any other form of the protocol.
7. **Run limits.**
   - The [bound](../../../proofs/moulin-majority.md#6-the-byte-level-bound-and-quantum-queries) holds for up to 2^64 runs and batches, 2^60 attempts, 2^23 key generations, 2^73 adversary messages and 2^39 ML-KEM ciphertexts to 2^20 keys. Calls keep no count of these.
   - The proof about this code assumes fewer than 2^52 calls in total across the honest parties. Signing a new message costs each honest signer at least seven calls, and a batch costs 20 more.
   - The proof further assumes at most 2^39 calls in each process, at most 2^31 starts and joins of key generation or resharing, and inputs shorter than 2^60 bytes.
   - If all parties are honest and every committee gets new host seeds, 2^20 host keys allow 209,715 committees of 3 of 5, or 10,485 of 67 of 100. The 2^23 counts started key generations; the proof about this code covers no more stored keys than these committees hold.
   - Since batches need no approval, the caller also caps the number of runs live at one time, and calls `Signer::end` on every run that the coordinator abandons.
8. **Lengths.** Before allocating memory, the caller rejects input longer than `signer::LONGEST`. It also bounds the length of any message to be signed.
9. **Stack.** A thread needs about 1 MiB of stack, because calls clear the stack in steps of 256 KiB.
10. **Common code.** All parties compute identical public values. Each committee has one setting, made up of layer, periods and lifetimes. No call stores this setting, so the caller stores it with the keys and never changes it.

### The coordinator

A coordinator that identifies cheaters also needs authenticated channels, deadlines and secret salts (section 9). It must keep at most one batch live, a ready batch included, and at most one signing session (section 10). These conditions are not checked by any call.

The coordinator creates a new `Plan` for each committee, because one stale name is all that f cheaters need to get an honest party named. In any call of `Plan::pick`, an unreachable party is recorded once or not at all. The consequence is that the set `Plan::pick` returns, or the set that `Plan::widen` derives from it, may still include an unreachable party, and in that event the caller opens no batch (section 10).

On the coordinator's channels, each message is bound to its run, phase and round, and duplicates are filtered out. A refusal or a restart must be delivered to the `Session` as silence, because in a round with fields an empty message names its sender.

Round by round, the coordinator's caller waits for all parties up to the deadline and passes every message to `take`, complaints included. The caller in the proof starts by passing the one-byte messages to `take_complaint`.

The caller's steps after a last reply are:

1. It calls `advance` and hands all that arrives by the deadline to `ReadyBatch::complaint`. Until that deadline it opens no signing session.
2. Where these calls produced findings, it combines them at the deadline, records them once and discards the batch. Where they produced none, it keeps the batch.
3. While the batch is live, it passes any later complaint on this reply to the same call, before the next request or round and before any call on an open round.
4. A pair from this call ends every live `Session` of the batch, after which such a `Session` reports no finding. For a pair that comes after the deadline, the caller records the pair once, discards the batch, and ends those runs at the parties.

After a last reply, the proof's caller passes one message from each signer, and no later complaint.

## Verification

`translate.toml` lists the code that Charon and Aeneas translate. The [theorems](../../../lean/ties/Refine/MoulinMajorityFull) depend on Lean's three standard axioms. In the table they appear under `Refine.MoulinMajorityFull`, and the `TOPS.txt` files found there list their modules.

The text below uses two defined terms.

By *the bound* we mean the bound stated in `MoulinMajority.OnBytes.combined`. Its terms include ones for MLWE, for SelfTargetMSIS (in the form in which the verifier calls H twice) and for ML-KEM with many keys. No theorem bounds these terms. The bound is at least 2^-82 in every case. If these terms are set to 0, a setting that corresponds to no security level, the bound is at most 2^-81 at 2^128 oracle calls and 2^-39 at 2^180.

A *stop* is a rare value, of a hash or of the random source, at which the code and the game no longer agree.

| Code | Theorems | Claim |
|-|-|-|
| the calls of `Signer` that change its state, with all runs of a party | `Stock.claims`, with `Stock.forgery_bound`, `bound_signer`, `_streams` and `bound_sizes` | Take a signature that Verify of FIPS 204 accepts on bytes under a stored key. It is a forgery unless each honest party of some set of at least t signers of one committee started a session on the message with these signers, on a share of the key and under a standing approval, and in a committee with the key the corrupt parties and the honest ones that approved it number at least t. A forgery, a panic, inconsistent reports or a share stored with no approval or by no run has a chance of at most the bound plus 2^-92, if host keys collide with chance at most 2^-200. Let Y be the term for the lattice problems at one key, and Z the term for ML-KEM. At R keys the bound is never below 2^-82 + Z + R · Y. At 2^128 calls and 2^23 keys the chance is at most 2^-68 for classical attackers if Y ≤ 2^-92 and Z ≤ 2^-84, and 2^-32 for quantum ones if Y ≤ 2^-56 and Z ≤ 2^-48. No theorem shows these conditions, which are chosen above what plain guessing of hash values reaches and, except for Z ≤ 2^-48, below the estimates for lattice attacks, so no level of security follows. |
| the same | `Stock.Circuits.bound_at_circuits`, `streams_at_circuits`, `stock_from_stock`, `bound_signer_key_only_at_circuits`, `bound_signer_at_circuits`, `bound_signer_over_light`, `solvers_named` | These are the forms to cite against quantum attackers, except for `bound_signer_over_light`, which gives the classical clause at the runs of the same solvers. The forgery of the first row, and the four events of `bound_signer` and the row after it (at outputs with at most 55 hints), are bounded by key-only forgery or EUF-CMA of ML-DSA-65 (its internal form on drawn keys, summed over keys) and by ML-KEM with many keys. All of them also keep their bound from the lattice problems. Each solver is a named circuit with four times the attacker's quantum calls and depth, twice its classical calls and up to 2^101 more (2^96 against ML-KEM, in addition to up to 2^86 calls in its game). For the event of the first row, the bound from the lattice problems also holds if the attacker calls SHAKE128, with the factors six and three. Private oracles assume a quantum-secure PRF, and data lie in quantum-accessible memory. The other rows on `Signer` run their solvers around the attacker's classical shadow, whose calls have no cap. |
| the same | `keeps_signer`, `transfer_signer`, `relay_cost`, `tests_decided` | Up to a stop, no call panics, and each reply is that of the game on bytes behind a fixed relay, whose calls are counted and whose work is not. So the event of the next row is at most as likely as in the game, plus the stops. The rows on `Signer` take the bound, and the cap on classical calls, with the relay's 2^40 (M + 2) calls added to the attacker's, for M moves other than oracle calls. |
| the same | `bound_signer` | A panic, a forgery without approvals, the key, an honest share, a false certificate or key file, inconsistent reports, or a share stored with no approval or by no run has a chance of at most the bound plus the stops. |
| the same | `bound_signer_unsigned`, `_keys`, `_disks` | The same with one more event each: a forgery where some honest signer opened no session, unequal reports or pair keys under one name, or a misfiled share. |
| the same | `signer_claims`, `TopWitness.controlGranted`, `Stock.Controls.panic_fails`, `forgery_fails` | Three of these bounds; values of the stops (2^-145 at 2^128 calls, under the same premise on host keys); and witnesses on a stand-in KEM that end at a first message, with no resharing. A program written by hand, which skips approvals, loses the game. The bounds of the first row are false of one that panics, and of one that stores the zero key. |
| approvals, calls on runs, `Reported::agreed`, `GroupKey::trust` and `reshared` | `Calls.claims` | On states that the proofs of the bounds relate to their model, with counts of approvals below 2^64 − 1 and certificates on which 256 bytes serve SampleInBall, and for calls on runs wherever the model returns, each gives the value, the kind of step or the error that a list of tests on plain data names, and a refused approval changes nothing. Which test fails inside a run is read from the code. No part speaks of chance. |
| `Session`, `ReadyBatch` and `Plan` in batches and signing, under one fixed caller | `coordinator_claims`, `coordinator_from_kem`, `coordinator_at_circuits` | Among the game's parties, on authentic channels and fresh salts, a panic, a blamed honest party, an unsound finding or, with at most n − t parties corrupt or late, too many failed sets has a chance of at most the bound plus a stop (2^-38 at 2^180 calls, below 2^20 batches, and at least 2^-6 at 2^64 batches and 2^73 messages). Events count once the coordinator has ended, under reported keys. A failure with no finding adds (b + 32) 2^-22.88 for b batches. Five kinds of play, which cheaters can force at any time, are not counted; a search that stops at its bound is no failure; and signatures are dropped. The second theorem gives the bound with no term for the lattice problems and with ML-KEM read at a named circuit. The third reads the first one's quantum clause at circuits. |
| `identify`, `Plan`, `widen` | `Plan.claims` | On well-formed input each call takes the step of the game's decoder or selector, or a pick stops at its bound on work. On sound findings and with at most f cheaters a plan blames cheaters alone, and with at most n − t faulty parties failed sets stay within the game's count. |
| `hash`, `field`, `lift`, `fips` | `Base.claims` | The Keccak code gives SHA3-512, cSHAKE256, KMACXOF256 and both SHAKEs as written by hand from the standards, and equals its models at standard tables. On values in range the rest gives the game's encodings, draws, fields and steps of ML-DSA-65, where no stream runs out and 256 bytes serve SampleInBall. |
| `ring::Held` | `signer_held`, `coordinator_held`, `circuit_claims`, four bounds in `_held` | The four bounds, their forms at circuits and the claims of `coordinator_claims` need no premise on the reductions mod P, and each call of the model of `Held` that returns gives what the translated call gives. |
| `examples/transcript.rs`, `vectors/runs.txt` | none: a [checked run](../../../lean/ties/test/moulin-majority-full-vectors.sh) | A test and not a proof. The translated code, compiled from its kernel terms, gives the values of the Rust code in recorded runs: a key, a batch and two signatures at 3 of 3; the same with a packed batch at 3 of 5; and a resharing whose new committee signs. It also gives each line of the vector file (3 of 4, 7 of 8, and packed 3 of 5 and 5 of 9, with spoiled batches). Lean's kernel checks only that a signature of the first run verifies. ML-KEM is tested there and not proved, and [trusted.txt](../../../lean/ties/test/moulin-majority-full/trusted.txt) lists the trusted parts. |

### Assumptions of the bounds

The bounds hold under these assumptions:

- 64-bit words;
- no more than f static corruptions, with committees fixed at the outset;
- independent random oracles, with entire matrices from ExpandA;
- fresh bytes on every call;
- one process at a time and a reliable disk for each host, where a member of both committees of a resharing is two hosts, each with its own seed, process and disk;
- the limits set in obligation 7;
- no more than 2^180 quantum calls in depth 2^32, and 2^180 classical calls;
- a Decaps failure probability no higher than 2^-174, and a probability no higher than 2^-255 of equal ciphertexts;
- no start or join while the source is failing;
- no tasks except on registered committees;
- no committee that lists the host key of an honest party at the place of a corrupt party.

### What the bounds do not state

The bounds cover security and nothing more. None of them:

- claims that an honest run terminates or produces a signature (they are also met by a program that refuses every start);
- bounds the leakage from error names;
- covers the single bit that separates an empty message from silence after a failed test;
- counts the solvers' work;
- runs both the parties and the coordinator as code within one play.

A second signature on an already-signed message does not count as a forgery, and neither does a first signature after an abort or after a withdrawal made once the first messages have been sent.

Except in the first row, in `Stock.Circuits` and in `stock_from_stock`, forgery verdicts rely on the game's verifier, which uses 256 bytes for SampleInBall. They leave t unread and treat a refused opening as approved, provided the approval stood.

The proofs and the tests are themselves checked by mutation testing of two kinds:

- Every mutation marked kill in `mutants.tsv` breaks a proof, and every harmless mutation in it leaves the translation as it was.
- Every mutation listed in [`tests/mutants.tsv`](tests/mutants.tsv) makes a test fail; most are in files that the translation never reads.

### Parts outside the proofs

No proof covers these parts:

- the compiler, Charon and Aeneas, the edits that `tools/translate.py` makes, and the models of Rust's library;
- `translate/prepare.py`, which treats each run as straight-line code between its messages and substitutes the four files of `translate/stubs` for their sources;
- the models written by hand for:
  - `link/line.rs`, `participant/host.rs` and `coordinator/channel.rs`;
  - ML-KEM and the disk;
  - the signer's record of a sharing (both answers about it are chosen by the attacker, so no theorem says at which parties a record stands);
  - the flag that a failed batch uses to end its sessions;
  - the random source and its check for zeros;
  - `room`, `wipe`, `aligned` and the spent-draw mark;
- the step that would substitute the translated Keccak code and `Held` for their hand-written models, each of which is checked only against its corresponding code;
- machine faults: `macros.rs` is read without clearing the stack, without a mark for `ct.sh`, with one evaluation where `twice!` makes two, with a table built afresh at each use and with `alike!` as `==`, and a guard is taken as an assertion;
- key generation and resharing at the coordinator, translated but with no claim attached, and the signatures the coordinator forms, which meet only a model of this proof;
- that a report's sender has a true index, and a join on a key that no honest party stores;
- `Signer::new`, `HostSeed`, `Committee::new`, `Session::finding_by`, titles and fingerprints;
- the wrappers `Signer::withdraw`, `Session::batch`, `Session::packed` and `ReadyBatch::signing`, for which their inner calls on bytes stand in;
- the hash that generates the salts, `attempts_left`, the names listed by a withdrawal, and most errors from the coordinator's calls;
- anything after a spent draw, timing, and memory wiping;
- the code of the list `Tidy`, which is modelled as `Vec` and holds the order of openings and the picks of packed batches.

## Differences from the specification

Items 1 and 2 bear on repetition and corruption over time, which the game does not model. The proofs ignore plays in which the coordinator lowers the number of attempts (item 5). They take a spent draw (item 6) into account but do not trace what happens after it. Unreachable parties appear in them only for `Plan`, and faults that a guard (item 10) catches do not appear at all.

1. **Sealed layer.** The sealed layer (section 15) is absent, along with any clock or expiry. A task takes the form meant for use without the layer, and the hashes of the dither seeds go out in round 1.
2. **Erasure.** This crate skips the erasure of section 11, rule 3. A valid key file neither ends a run nor erases an old share. It follows that old committees sign, and count toward the corruption bound, forever, and the crate forgoes the claim that section 11 makes under mobile corruption. The mark of rule 2 is the key file's message, saved under the hash that this message holds. `Signer::step` writes it once the last echo has passed, and `Signer::vouch` refuses without it. A file signed with no true mark has the bytes of a key file, and retires old shares at each host that keeps rule 3, even if only t new parties have stored.
3. **Committees.**
   - A committee ends with a label and a title. The label starts with the order number, and a resharing may not change the title.
   - A description accepts approvals of both kinds, for key generation and for a resharing to it, but under section 11 it may serve only one.
   - Both approvals and `Session::resharing` check that the two committees of a move have no host key in common. Section 2 puts this check in Admit.
   - For a join, both committees come from an approval. For a start, the new committee comes from an approval and the old one from the stored share that the approval names.
   - In this way every run makes the check, but `GroupKey::reshared` does not.
4. **Draws, salts and host seeds.**
   - A draw applies cSHAKE256, under one label, to source bytes, hedge and count, and its purpose (section 12) is the count modulo 4.
   - To make a salt, 64 source bytes are hashed under the label `salt`.
   - Host seeds are raw source bytes, with no order number in them (section 11, rule 1).
5. **Large batches.** When the deal of a batch is over 2^24 bytes, the batch is refused and the coordinator lowers the number of attempts.
6. **Length of a draw.** A draw of n values reads at most 2n + 1024 samples and then ends the run. The appendix on bytes reads max(2^22, 2n) + 1024 samples and then continues with zeros.
7. **Approvals.** Approval of a message, or of a resharing at an old party, takes place only under a key that has its certificate, and approvals do not name a signer set. An opening that is refused with `Unapproved`, `SigningRefused` or `NoSuchRun` leaves the batch live, in line with Table B of [the proof](../../../proofs/moulin-majority.md), and any other error drops it.
8. **Encodings.**
   - A stored share has its own encoding, which contains a tag, the image of the key and the old name.
   - A reply has two parts and a round number, and no length prefix.
   - The title is also covered by the word.
9. **Counting complaints.** After a complaint or a false form has failed a run, the deadline is not known to any call, so subsequent complaints and false forms are counted at that `Session` until `finding` is called. At a `ReadyBatch`, pairs after the first are counted until the `ReadyBatch` is dropped.
10. **Guards.** Guards are added.
    - Each share or padded value that a party computes after the commit point and sends is computed twice. Exceptions are its shares of the late seed, of the two bits of the key test and of a resharing's coins, which are sent as the party holds them.
    - Some checks are made twice.
    - A mismatch ends the process, except in two checks. A failed second hash of a stored share rejects the share, and a failed second check of a key's certificate rejects the approval.
11. **SampleInBall.** SampleInBall reads its stream with no limit, but the specification cuts the stream off at 256 bytes. The probability that the two differ is below 2^-256.

## Limitations

A cloned or restored process, or repeated random bytes, can reveal the key. Any f + 1 stored shares determine the key, and resharing does not revoke any of them. A finding binds only the coordinator. A replay holds all the replayed parties in memory at the same time.

The guards offer best-effort protection against a single transient fault. A fault that repeats escapes them. So does a fault in a value that both computations read, for example the matrix A, the weights of the tie test or a share in memory.

Operations on secrets are written with no secret-dependent branch or address. Launched from the code/ folder, the check `bash ct.sh moulin-majority-full` runs `examples/ct.rs` on x86-64 and on x86-64-v3, by default and at optimization level z (`CARGO_PROFILE_RELEASE_OPT_LEVEL=z`). It flags no exception apart from overflow checks and places inside the crate `ml-kem`, and it lists those places without ruling on them ([common/kem](../../common/kem/README.md) attributes them to the sampling of the public matrix). Values that the code marks as public do steer branches and addresses: a party's messages, test verdicts and the bit by which a draw rejects a sample. The check traces the coordinator's salts until their reply is sent.

A panic must unwind, because unwinding wipes what a step holds in wiping types and clears the stack. The plain vectors of a message or of a stored share under construction are left in memory. Values that the test `Fit` (src/shamir.rs) reads from rows that the coordinator holds are freed unwiped, whether or not the rows fit, except in `open::fitted`.

Bytes that a value does not use can contain stale bytes from the stack. In honest runs of each kind, `tests/wipe.rs` finds no stretch of four such bytes in the blocks of up to 64 KiB that parties free. That result guarantees nothing for another compiler or for other flags. Bytes that an earlier call overwrote are invisible to the test, and it never looks in the coordinator's blocks.

## See also

- [Page](../../../ideas/test-hidden/moulin-majority.md)
- [Benchmark rows of moulin-majority](../../../benchmarks/designs/moulin-majority.md)
- [Benchmark rows of moulin-packed](../../../benchmarks/designs/moulin-packed.md)
- [Lean model](../../../lean/MoulinMajority)
