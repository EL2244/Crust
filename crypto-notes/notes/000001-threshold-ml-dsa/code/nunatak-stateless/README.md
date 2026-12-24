# nunatak-stateless: a stateless 3-of-4 signer for ML-DSA-65

The crate implements threshold signing with an ML-DSA-65 key shared among four parties. Any three can produce a signature, and one of the four may be corrupt. Apart from a cache covering one session, which they are free to lose, signers hold no state from one request to the next, and they use no random bytes. As a result, each message has a single signature within one dealing and one version of the rules, and a party answers safely even if it is copied, rewound or queried anew.

Four ingredients go into the construction:

- Secrets are split additively into four pieces, each held by three of the parties.
- Pieces of nonces and of attempts are computed from the message and from seeds held in common by three parties. An attempt is a pairing of one nonce with one challenge.
- The message also feeds into the masks of an item's tag.
- The masks, pads and shares of a round all depend on a hash of the transcript of the session.

[specs/nunatak-stateless.md](../../specs/nunatak-stateless.md) holds the specification, [proofs/stateless-four.md](../../proofs/stateless-four.md) contains the design and its proof, and [ideas/test-opened/stateless.md](../../ideas/test-opened/stateless.md) describes the idea.

A session involves three parties, one acting as the dealer D and two as the evaluators E1 and E2. The facts that the evaluators report are roundings and failures, and the coordinator stores them indexed by party. The measured rows label the design stateless-four. The crate reuses its proofs, fields and tags from [nunatak](../nunatak), which implements the three-party signer Nunatak.

## Security model and assumptions

The adversary statically corrupts one of the four parties. Beyond that, it may run the coordinator and the network and may copy or rewind honest signers, though not their key-generation disks.

The premises listed below underlie both unforgeability and uniqueness. Uniqueness holds within each dealing and each version of the rules (`oracle::RULES`). Unforgeability holds, with the counts summed, across dealings on fresh seeds, each with one corrupt party named before that dealing, and across versions that run these signing rules under numbers no other version uses, draw the long-term keys of tags in the same way as these rules, and run key generation under the version named by its purpose ([several signers on one key](../../proofs/stateless-one-key.md#several-signers-on-one-key)). The premises are:

- the strong unforgeability of the hedged ML-DSA-65 signer when t is given;
- decision MLWE for the masks;
- a premise about ExpandA;
- PRF security of KMACXOF256;
- cSHAKE256 as a random oracle, queried classically.

[The ladder](../../security/ladder.md) ranks these premises. A bound under quantum queries exists for one version of the rules and for runs that stay within the count of attempts. With one more premise, about KMAC, it covers [one dealing](../../proofs/stateless-four-adaptive-quantum.md#the-bound-under-quantum-queries) of a key output by `generate` or of a key that has not signed before. With one more premise, about SHAKE256, it also covers [generated keys](../../proofs/stateless-four-adaptive-quantum.md#quantum-queries-in-key-generation). A message is considered approved as soon as two honest parties have answered on it.

## Keys

A key is either split by a trusted dealer from a stock key (a key of unmodified FIPS 204), or generated with no trusted party. The proof admits an imported key only if ML-DSA.KeyGen produced it from a secret uniform seed, if no one else has read it or holds a copy, and if no other dealer job, before or after, uses it. [Its earlier signatures](../../proofs/stateless-one-key.md#an-imported-key) on known messages, whether hedged or deterministic, produced in a loop of at most 13,107 passes, are counted with the calls of the stock signer and contribute two terms for SHAKE256.

Key generation with no trusted party ([design](../../proofs/stateless-keygen.md), [specification](../../specs/nunatak-stateless.md#14-key-generation-with-no-trusted-party)) extends the basis with ML-KEM-1024, ML-DSA-65 identity keys, a step on two sets of key tags from one giver ([Lemma S9](../../proofs/stateless-four-signing.md#sets-of-key-tags-and-names-of-keys)), and a factor per list on which a key opens. The failure rate of ML-KEM-1024 over uniform seeds counts against safety. The worst-case rate over seeds is an assumption and [bears on blame only](../../proofs/stateless-engine.md#what-the-failure-rates-of-ml-kem-pay-for).

## Building and testing

```
cargo run --release -p nunatak-stateless --example demo
cargo test -p nunatak-stateless
cargo test -p nunatak-stateless --features cheat
cargo bench -p nunatak-stateless --bench rows -- quick
cargo run --release -p nunatak-stateless --example costs -- rates
cargo run --release -p nunatak-stateless --example costs -- schedules
```

The example `costs` counts pass rates, bytes and rounds of signing on fixed seeds. Its reports are [runs/rates.txt](runs/rates.txt) and [runs/schedules.txt](runs/schedules.txt). In the second report each letter records the verdict on one attempt. w, h and F mark a failure at [the tests (T1), (T2) and (T3)](../../specs/nunatak-stateless.md#53-tests-and-the-response) respectively, and S marks a signature.

Enabling the feature `cheat` lets `-- --ignored` run the sweeps; these last several minutes. The feature also provides the hooks that the tests call on, namely lies (`party::Lie`, `keygen::Lie`) and a read of an evaluator's pair (`Party::held_pair`, in [src/party/cheat.rs](src/party/cheat.rs)).

When the feature is off, `cargo test` leaves out:

- the three files that [Cargo.toml](Cargo.toml) assigns to the feature (checks, keygen_cheating and keygen_givers);
- individual tests in the remaining files that tell a lie;
- the refused sessions in tests/wiping.rs and most of the ones in tests/wiping_values.rs.

The demo, the benchmark, ct.sh and, with the feature off, the vectors and the rest of tests/ exercise the library as built, hook-free. The unit tests define two further hooks for themselves, a fault on an identity key and a count of calls.

## Code layout

Each row of the table below pairs a step of the specification with its functions.

| Step of the specification | Function |
|-|-|
| Oracles (section 3) | oracle::prf, view, mac, coin_point; link::eta_mac |
| Stored keys, import (section 4) | keys::Keys::encode, decode; keys::import, generate |
| Pieces, indices, shift | pieces::Nonce::expand, Masks::expand, commit_piece, shift, index |
| Sessions, views, slots, links | link::Session, Session::first_view, next_view, encrypt, decrypt |
| A request and its reply (Algorithm 8) | party::Party::answer, answer_named; link::Request, Reply, stamp, formatted |
| The adder on a plan | adder::Adder (deal_round, open, deal_products, hear, top, output); plans NONCE_SERIAL, COMMIT_SERIAL, NONCE_PAIRS, COMMIT_GROUPS |
| The three proofs | check::prove, check::first, check::second, on nunatak::proof; check::misses and check::differs for the verdict |
| Rounds of a session | party::Run::start, Run::step (dealer_round, evaluator_round) |
| Steps 6 to 9 | party::Run::step_six, step_seven, step_eight, step_nine, assemble |
| Tags on responses | tags::lasting, key_tags, poly_tag, prove, expect |
| Tests (T1) to (T3), z, hints | sign::low_test, window_fails, high_test, response, signature |
| Facts and cookies | link::cookie, link::directed, party::needed_facts |
| The coordinator | coordinator::Coordinator |
| The signature in the clear | reference::sign_in_clear |
| Key generation: byte forms (14.3); Algorithms 24 and 25 | keygen::wire; seeds::gather, judge; keygen::Party::deal, accept, forward, marks |
| Algorithms 26 and 27 | engine::prove, ends, check; keygen::Party::commit, prove, ends, cubes, open_key, finals; key::factors |
| Algorithms 28 and 29; the published key | keygen::Party::finish, repair, pair_with, tags_in_full, restore; Disk; Published |
| Its coordinator (14.9) | keygen::coordinator::Coordinator::new, take_over, restart, requests, take, deliveries, delivered, awaits, repair; keygen::Party::finish_named |

## Formal verification

Theorem 1 of the design has a [Lean](../../lean/Stateless) proof, for a model where key generation, the PRF and the oracle are ideal and the masks are on 252 and 18 values ([scope of the theorem](../../proofs/stateless-four.md#5-theorems)).

Two refinement proofs relate the code to its models:

- [lean/ties/Refine/Stateless](../../lean/ties/Refine/Stateless) connects this crate to its model of sessions, in which steps 1 to 5 are ideal.
- [lean/ties/Refine/StatelessKeygen](../../lean/ties/Refine/StatelessKeygen) connects key generation to a Lean text of section 14 of the specification. This proof is not part of any security game.

| Rust | Lean | What it shows |
|-|-|-|
| pieces, sign, tags, the readers of link.rs, the rule on facts, steps 6 to 9, answer, the rounds and links of party.rs, Keys::encode and decode in both forms, import, the coordinator | Refine.Stateless.refines | Pieces, tests, signature and tags are the model's values on inputs in range. On all incoming bytes, the readers of requests, the rule on facts and steps 6 to 9 give the messages, facts, signature and kinds of abort of the tie's own steps on bytes (only the game of the next row joins these steps to the model). For all stored keys that decode, the following are as Statement/Steps and Calls state: answer with the M' that it forms, rounds, links with the names of pair keys, the refusal of a session whose pair keys or key tags are missing, and Keys::decode, encode and import. From keys that decode, no answer of a party and no call of the coordinator (new, requests, take, rekeyed) panics, and the coordinator reports only a signature that verifies. Premises: oracle.rs and the other outside calls return the stated values (third row), requests have under 2^40 bytes, and the coordinator has an order of under 2^20 triples and takes at most 2^20 calls with no setter. |
| start, steps 6 to 9, the reports | Refine.Stateless.secure, securePrf, secureOnDemand | The game is on these, not on answer itself. Its keys are ideal and fixed (no pair key or key tag is missing or false, which key generation need not give). Steps 1 to 5 and links are ideal, the seeds' values are uniform, ExpandA is cut at 336 candidates an entry (no party exists where these do not suffice), and one static corrupt party of four makes classical queries. In this game the bounds of the model of sessions hold on their own premises, plus 9 n / q^9 for n moves of steps 7 to 9 and the chance of a forged cookie or MAC. That chance is at most the MAC's advantage as a PRF under six uniform keys, plus 2^-256 for each request for attempts. The distinguisher of securePrf draws its tables whole (2^512 entries); secureOnDemand has the same bounds for one that draws the entry of a label when it is first read. Calls and time are not counted, and no term pays for the other uses of these keys (the key's digest, the digest of stored keys, links, proofs, notices of refusal, the key tags that key generation sends, public names). A message counts as approved in this game once a session on it passes step 5, and neither the caller's approval nor the form of M' is read. A party keeps no count, so the bound with no cap on attempts is the one that binds the code. It pays 2^22 MLWE terms for each request for attempts, refused and repeated ones too. At one request for each of 2^64 messages this is a loss of 86 bits, where the margin under Limits counts 73. The game has no instance at the crate's own hashes and no term for KMAC as a PRF on the seeds. Refine.Stateless.sources shows that distinct cells of its tables read distinct inputs of KMAC, and that each reading is uniform up to 2^-319 on a uniform stream; no claim joins this to the game. |
| oracle.rs | Refine.Stateless.bodiesRun | It is KMAC and cSHAKE under its labels, with the samplers on them. It meets the first row's premise on outside calls if each stream holds enough values for its sampler (assumed). |
| keygen (a party, seeds, key, wire, disk, published), engine, extension, bytes, keys::pair_name | Refine.StatelessKeygen.refines, loadsKeys | On all inputs under 2^48 bytes, each call of a party returns and gives the reply or kind of refusal, the next state and the stored keys of the Lean text. The same holds for readers, and for writers, the judge of complaints and the tests of a published key on values of the sizes that readers give. The signer loads the final state's keys, unless a pair key or its name is zero. Nothing is shown of an adversary's chance, of progress, or that keys agree. |
| (the Lean text alone) | Refine.StatelessKeygen.writesOnce, oneView, honest, restarts, roundTrips, oneList, listsMet, mixes | At most one digest of a list gets three commits, across restarts, reported losses and new draws, unless a commit is forged; an unreported wipe gives two (listsMet). The seed of a set changes with each contribution and a pair key with the peer's part, short of a named collision. Over answer, finish and name_coordinator, the mark, the commits and kd stay once written. A party acts on one list once it has commits, and on one view at a time. No complaint on the header or digest that an honest party signed proves its item false but by a named collision or failure of ML-KEM; forged signatures are outside. Until a step shows a collision, a restart takes back the party's own disk if its own signatures verify. Readers take back what writers wrote, for values of the sizes and forms that readers give (a disk too, if two sets of key tags with one hash are equal). |
| keygen::coordinator | Refine.StatelessKeygen.coordinates, filed, unrepeated | Within 2^20 calls, from a start on inputs under 2^48 bytes and under 2^20 earlier keys, none panics on any replies or stored disk. It keeps only replies that name its last request to their party, and it takes one outcome for a delivery, under its name. Its messages since a start differ unless two stamps collide. It restarts only on a disk whose digest reads its key (anyone can form these digests, the name of a delivery does not cover its outcome, and an older disk passes). Between restarts a named party stays named and is asked nothing, a certificate that no party showed arises at most once, and each Commit that a party reads holds the one held or none. What else it asks, sends, signs, stores and publishes, and whom it names, is outside, and no witness has it send a message. |
| oracle.rs, and the calls of ext.rs on identity keys | Refine.StatelessKeygen.bodiesRun | Beside calls of ML-KEM that return values of the right lengths, and with the sampler uniform of the crate nunatak, they meet the premise of refines, loadsKeys and coordinates on outside calls, if each stream holds enough values (assumed). The model has no faults, so it shows nothing of the second run of an identity signature. |

Limits on calls and bytes are already given in the table ([bounds](../../lean/BOUNDS.md#s50)). In addition, the refinements assume that no sampler's stream runs out of values. Should a stream run out, the model falls back to candidate 0 and the code never returns ([streams](../../lean/BOUNDS.md#s30), [samplers](../../lean/BOUNDS.md#s31)). Both the code and the model draw the challenge from 256 bytes of its stream and, if those bytes are exhausted, keep a lighter one ([challenge](../../lean/BOUNDS.md#s3)).

The refinement proofs are silent on:

- the values that steps 1 to 5 compute and send (for these rounds the proofs show that they return, make their last checks and send and receive the hash of an evaluator's key tags, but not that they pass on honest input);
- whether links are secret and authentic, and what a pair key's name binds;
- the security of key generation, ML-KEM, and progress;
- for the signing coordinator, what its requests contain (stamps included), its check that an answer names the open request, the changes that `rekeyed` makes, and its setters and getters;
- refusal notices, reference.rs, `generate`, `ext::identity` and the `cheat` feature;
- whether KMAC and cSHAKE are secure;
- the compiler, the translators and their models;
- wiping and timing.

Machine words are 64 bits wide.

Every source change that [mutants.tsv](mutants.tsv) marks kill makes a proof fail. Its two harmless changes, which leave the translation identical, do not. The same holds for the changes to key generation (mutants-keygen.tsv, mutants-keygen-coordinator.tsv, mutants-identity.tsv) and for the two controls in the first of these files.

## Testing

### Execution of the translation

The script [stateless-run.sh](../../lean/ties/test/stateless-run.sh) compiles the translation with its oracles, as a test that proves nothing. It reruns the signing in the vector file, from the seed of a dealt key to its signature, and signs a second time on the other plan, with names attached to the pair keys; FIPS 204's Verify, in its Lean form, accepts both signatures ([StatelessRun.lean](../../lean/ties/test/StatelessRun.lean)). The driver and its seeds and digests are written in the test. Altered seeds, altered messages and planted faults end in the named outcomes.

### Signing

Tests check the signature against the definition in the clear, whichever roles are chosen, with several schedules, both plans, lost caches and restored copies. On all four plans, honest runs satisfy the adder's relations and a lie breaks them. Cheating moves made next to an honest run are refused or outlasted.

### Key generation

These tests put lies into the same runs as late parties (all pairs in the sweeps), restarts, losses, changed disks, replaced coordinators and requests from other senders, also at random. tests/keygen_from_text.rs builds key generation anew from the specification, on mldsa and kem alone, with the same bytes.

### Mutation tests of the checks

Each change in tests/mutants.tsv deletes or weakens one check, label or wipe, and makes a test fail with the feature `cheat` enabled. Comment lines in the file name 17 checks that another check of the same call implies or that no input reaches, wipes of single arrays on the stack, which the public calls clear whole, and a few wipes that another write repeats, that no input reaches or whose frames hold no fresh bytes that a test finds. Other checks are given no row, for example parts that another check implies, arms of a match, and the rules the coordinators follow to order their work.

### Timing

Constant-time behaviour is not proved. On x86-64 and x86-64-v3, `bash ct.sh nunatak-stateless` finds no secret-dependent branch, index or division in one run. The run is defined in examples/ct.rs and exercises:

- a dealing;
- a signing with a refusal on (T3) and a fact under a pair of MACs;
- refused false tags, cookies, pairs and link MACs;
- key generations in which nobody cheats, with two sessions signed under the keys they output, with a complaint and whole requests, and with a restart and a repair.

### Wiping

Wiping is done on a best-effort basis.

- tests/wiping.rs scans freed blocks after a dealing, after the drop of its output, after a signing and, under the feature `cheat`, after a refused session. It finds no piece, seed, key, salt, product with c, xi, xi', index, long-term key, dealer's tag, plain message or value read from one. The same goes for working planes after an honest run of the adder on each plan.
- A party drops its session when its part is over, and `Party::answer` clears its stack. ct.sh turns up no secret left on that stack by the signing in its run.
- tests/keygen_wiping.rs looks for the secrets of key generation in freed blocks.
- tests/stack.rs scans the stack after a dealing, after a notice of refusal and after the calls that read or write keys or a disk, and looks for the fresh bytes of stamps after a coordinator has started or made requests.
- tests/wiping_values.rs hunts freed blocks for further working values, including those of reference.rs.
- tests/stack_calls.rs inspects the stack after the calls on an identity secret, each answer of a signing, each step, start and restart of a party in key generation, and some calls of the modules.

Where ct.sh still lists blocks that a library frees, they hold values in the form they are sent, public keys, t and hashes.

## Duties of callers

With dealt keys, safety depends only on the duties set out below for the dealer and for a party's caller. Progress additionally depends on the coordinator's caller.

### The dealer

The crate splits a key and reads stored keys. The hand-over of dealt keys falls to the caller, as set out in [section 4.3](../../specs/nunatak-stateless.md#43-import-by-a-dealer) of the specification and [Tables D and E](../../proofs/stateless-four.md#9-the-hand-over-of-dealt-keys) of the proof. None of the code performs this hand-over. [Its proof](../../proofs/stateless-one-key.md#the-hand-over-of-dealt-keys) relies on ten premises concerning links, stores, hosts, the dealer, callers' words and one corrupt number named at each dealing, and some of these go beyond the rows of these tables. The dealer proceeds as follows:

1. It uses a fresh, secret and uniform seed for every dealing. The only seed the calls refuse is one that is all zeros, and a seed that is known or repeated reveals the key. It may hash the bytes together with the job's secrets, the list and the count ([the hedge](../../proofs/stateless-one-key.md#the-bound-with-this-hand-over)), but link keys and coins must come from a sound source in any case. The bounds under quantum queries do not cover the hedge.
2. Before it sends, it stores the map from holders to their numbers, and a retry hands the same bytes to the same holder under the same number. Whoever holds the keys of two parties holds the full key, and for this reason a new holder requires a new dealing. The dealer refuses a list with two equal link keys, and a kd that it has dealt before.
3. It delivers each party's keys over a private, authenticated link.
4. Before the sealed bytes of each send go out, it tests them against the digest it expects on this link, and sends nothing if the test fails.
5. It waits for all four parties to report, on these links and under a label of its own, a digest of the bytes that it dealt. If false keys are filed first under the true dealer and kd, they block the true ones for good.
6. Once all four digests equal those of the bytes it dealt, it stores the string for outsiders (below), already authenticated, and sends it only after the erasure that follows. It erases its seed, the stock key, the dealt bytes and their digests, all copies, the key of its links (used for this job only) and the memory of the process that dealt.

All that the dealer stores for a dealing, including the map, ends in a single digest, which it verifies on every read. Every report names its kd. A report of stored bytes on any kd other than the current one is dropped and ends nothing.

The dealer starts a new dealing after a refusal, a mismatched report, a failure of this digest, or a string on a wrong link. In that case it hands out nothing further from this dealing and deals again from a fresh seed. After a wrong link, it does so only from a list that its caller supplies anew. Apart from an imported key itself and the link keys, the new dealing has no secret, coin or key in common with the discarded one.

For an imported key, the dealer hands a new dealing out to its holders only after three holders of every earlier dealing have reported their erasure. These three must include every such holder that is on the new list, unless all four are on it. A holder that received two strings of one dealing has the key, and in that case an imported key is abandoned. The same applies as soon as a string has reached anyone outside the list, because that string together with the string of one corrupt holder is enough to recover the key.

The dealer records the old kd as void at two points. The first is before it sends an erasure order. The second is the step that detects a false report or a string on a wrong link. It does not count any report of stored bytes on a void kd, and every erasure order it sends names both kd and holder. Before each void and each erasure order it tests an imported key as it reads it from its store in that step, and if the test fails it erases, voids and sends nothing, since the holders then have the only good copy. After such a failure at a void it stops until its caller gives an instruction (section 4.3). The dealer never restores its record of numbers and voids. After it has erased an imported key or the key of its links, it sends no erasure order. For orders, reports, the record with its note, and leaving holders, it follows the remaining rules of [section 4.3](../../specs/nunatak-stateless.md#43-import-by-a-dealer) and of [its tables](../../proofs/stateless-four.md#9-the-hand-over-of-dealt-keys).

### Links and erasure orders

Both ends of each link are authenticated, and the links have forward secrecy. The link keys are used for all dealings of one job and never for another job. A job is either one imported key or a run of drawn keys that ends when one of them is given out.

On an erasure order the holder erases the keys that it filed under this dealer and kd, and no others. With them it erases the running Party, each copy and the list of approvals. Even a holder that filed no such keys sends a report. An erasure report names kd and the dealer. After sending it, a holder refuses all later keys under this kd from this dealer. The order does not stop keys from another dealer, or any repair of generated keys.

A party that withholds or falsifies its report can choose among the dealings, which is why the caller gives each job a cap on its dealings. The dealer deals only while its count of dealings lies under this cap, and stores the raised count before it sends. With no holder named in dealt keys, an outsider obtains from the dealer, in one authenticated string, the public key, the list of holders, their link keys, kd and the version of the key tags. The dealer releases this string only once four reports match, and from that point it considers no further report and voids nothing.

### The caller of a party

The caller of a party:

- gives each call of `Party::answer` both the context and the message it approves;
- accepts dealt keys under a key's digest kd one time only, and from that key's dealer alone;
- accepts an erasure order on no link except that of the dealer under which it filed these keys, which means it accepts none for generated keys;
- reports dealt keys only when they are durably stored, by a digest of the bytes as it reads them back from its store, never erases them on a timeout or at a restart, and reports an erasure only when the erasure is complete and no write of these keys can still take effect;
- files each list of approved messages with the keys that one dealer or one purpose gave, never retrieves such a list by kd or pk alone, and deletes the list at the same time as these keys, because a request names no key and keys under a copied kd and pk can come from anyone;
- guards the secrecy of the stored keys, the key of its link to the dealer among them, and shields them from other writers; with blind writes, [4,534 loads read a seed](../experiments/attacks-stateless/tests/signing-stores.rs);
- stops the host at a refused load of stored keys until a person looks, since a restart is one more load;
- for [the levels of an imported key](../../proofs/levels.md#the-stateless-signer-on-imported-keys), obtains the dealing's list from an authentic source and approves only for that list, with its party at the filed number. The dealer's string for outsiders is an acceptable source but is released only after four reports, so signing alongside a holder that withholds its report requires some other source;
- keeps [the rule on copied lists and dealers](../../specs/definitions.md#reports-and-committees);
- never lets one process hold the keys of two parties.

### The caller of the coordinator

With dealt keys, callers have no further duty for safety, under any coordinator and network, provided that parties compute identically and without faults (see Limits). For progress there must be three honest parties that approve and serve only known coordinators, at a bounded rate. There must also be a caller of `coordinator::Coordinator` with authentic links to each party, over which honest answers arrive within some bound, which may or may not be known. This caller:

- gives 32 fresh secret bytes for the stamps of requests;
- passes an order listing all four triples;
- forwards to `Coordinator::rekeyed` each party's report of new stored keys under this kd, with the draw numbers on its disk. For each kd the caller saves the highest numbers below 4, and hands them in before both the first request and `file_cookie`;
- gives requests names when they go over a network (`Party::answer_named`, `Coordinator::take_named`);
- discards any refusal that `Stop::decode` rejects;
- runs a timer with increasing timeouts.

The timer on a request keeps running until an answer to that request is taken, that party is sent a new request, or the party leaves `Coordinator::open`. If the timer runs out before any of these, the caller reports the party as silent. A report handed to `Coordinator::rekeyed` can close a request, so the caller calls `Coordinator::requests` after each one, except between the kept numbers that it hands in first.

### The caller of a party in key generation

Here safety depends on [eight duties](../../specs/nunatak-stateless.md#141-setting) of a party's caller. The caller:

- approves a purpose for a single use. It calls `Party::new` only while no reply, refusal or outcome has left under that purpose, keeps no backup before the number 0 is stored, and first erases each disk and backup of an earlier such call, including a refused one ([why](../../proofs/stateless-engine.md#from-hidden-keys-to-the-signers)). A purpose with a blank identity key is refused ([run](../experiments/attacks-stateless/variants/identity-blank.toml)). It names each coordinator that the callers appoint, again after a loss;
- after each call, including a refused one, and before any reply, refusal or outcome leaves, writes `Disk::encode` in one atomic and durable step. If a write fails, it sends nothing and restores the party;
- runs one process on a disk, with one call at a time, and restores only from the last write. A refused disk or a backup goes to `Party::after_loss`. A lost head, or a backup of an earlier draw, goes to `Party::redraw` under a higher draw number, at most three, counted off the disk;
- stores purpose, draw number and notes of loss in a record apart from the disk. It creates that record only when it approves the purpose, closes it with a digest, writes it in a single atomic and durable step, guards it against other writers and never restores it. It writes the note before a backup takes the place of the last write, treats the disk in place as a backup while this note stands, and clears the note only once the write after `Party::after_loss` or `Party::redraw` is complete. It stores the number 0 after the first write and before the first reply, refusal or outcome, and from then on a missing disk with no backup counts as a lost head. It raises the draw number before it calls `Party::redraw`. If a read fails or finds no record, the caller stops the party and calls none of `Party::new`, `restore`, `after_loss` and `redraw` until a person has looked into it. `Party::new` requires a record that passes and contains no number. Unless this person knows that no reply, refusal or outcome has left, a new record holds a note as for a backup and the last draw number, or 3 if that number is not known, in which case the disk in place goes to `Party::after_loss`;
- treats a head that `Disk::head` reads and `after_loss` refuses as showing a wrong purpose, party or version, or an identity secret that changed at rest, rather than a loss of the head. Once the input is corrected, a backup still does not go to `restore`;
- reads `Party::stored` after each call. If the keys changed, it first removes any dealt keys under the same kd with their list, and then drops its signer with the cached session and builds a new one on the new keys, in one step with the write;
- for progress, reports kd and the draw numbers on its disk to the signing coordinators once the new signer is in service, but not while an old one remains;
- keeps the identity secret, each write and each backup secret and out of reach of other writers. It erases those that are replaced, but, once a reply, refusal or outcome has left, keeps a refused disk until the party has keys again;
- never signs under the identity key on an asker's behalf, whether on a body the asker supplies, in a context the asker picks, on an external mu or through Sign_internal. A single such signature counts as a hello, and combined with one corrupt party it reveals the group's key. Other uses require a dedicated fixed context, deterministic pure ML-DSA and the same fault checks;
- uses the key only once `Published::ready` holds.

### The caller of the key-generation coordinator

This caller:

- writes `Coordinator::disk` before requests leave, and restarts the coordinator from its last write. Whoever can write this disk counts as corrupting the coordinator;
- gives a coordinator that takes over or restarts the keys of all named coordinators;
- calls `Coordinator::deliveries` in the status Deliver alone;
- gives each start 32 fresh secret bytes for the stamps by which an old answer is dropped;
- has authenticated links;
- waits on a party while `Coordinator::awaits` holds, until its timer expires. An old answer does not end the wait, and neither does a refusal of a request, which names none;
- reports a timeout on a delivery as a refusal (`Link`) under the delivery's digest (`wire::answers`);
- files each other outcome under the digest that the party sent with it (`Party::finish_named`);
- accepts a reply only from the link of its party; the name of the party in a reply guards only against a filing error;
- lets a round last until honest answers are in;
- repairs each party that `owes_repair` names, or whose caller reports a loss or a new draw.

Parties accept requests from any sender, so for progress the caller of a party serves known coordinators alone, at a bounded rate.

## Limits

- **Stored states.** Two stored states expose the key, and with it all past and future signatures. A key-generation disk counts as one state, including an old or replaced one, and so does the identity secret alone. With a corrupt party, a single well-placed fault in c, an index, a label or psi on a repeated request can also leak the key, as can unequal implementations: each kind gave a forgery in a run ([c](../experiments/attacks-stateless/variants/signing-fault-challenge.toml), [index](../experiments/attacks-stateless/variants/signing-fault-index.toml), [label](../experiments/attacks-stateless/variants/signing-fault-label.toml), [product](../experiments/attacks-stateless/variants/signing-fault-product.toml), [bit](../experiments/attacks-stateless/variants/signing-fault-bit.toml), [unequal implementations](../experiments/attacks-stateless/variants/signing-unequal-builds.toml)). Many faults at two parties leak the key with no corrupt party. Faults are covered only by computing twice and comparing, which the code does for identity signatures and nothing else.
- **Margin.** The margin is counted in gates against one ML-DSA-65 key at 2^64 messages, for an ideal dealing: the first two figures are for classical queries, the third for quantum queries. It is negative on both rungs in both models<sup>[estimated](../../security/margins.md#variants)</sup>. On the ladder, rung 1 is the standards, rung 2 is ML-DSA-65's lattice problems, and rung 3 is MLWE at other distributions or sizes.
  - On rungs 1 and 2 it is -73.0 bits. There the masks reduce to the MLWE instance of ML-DSA-65 itself. The Lean bound that binds the code pays for each request for attempts and loses 86 bits in place of 73 (table above).
  - On rungs 1 and 3 it is -6.7 bits. There MLWE is assumed at the widths of the masks themselves: m on 252 values, m' on 18.
  - [With quantum queries](../../proofs/stateless-four-adaptive-quantum.md#the-bound-under-quantum-queries), for runs within the count of attempts and under a premise about KMAC, the margins at depths 2^40 and 2^64 are -73.0 and -71.1 bits on rungs 1 and 2, and -13.4 and -11.5 bits on rungs 1 and 3.
- **Versions of the rules.** Once two versions of the rules sign with one stored key, copies of a triple under the older version produce a second valid signature ([run](../experiments/attacks-stateless/variants/signing-version-two.toml)); one old copy beside the cheater is refused. A dealing of the key under another seed has the same effect, and two states of the older dealing still forge, while an old and a new state do not. Two imports of the key under one seed are equal, so dealing again from that seed retires nothing: it gives one signature, and an old and a new state forge ([runs](../experiments/attacks-stateless/tests/signing-dealings.rs)).
- **Strings on wrong links.** A string that is found on a wrong link after a drawn key is given out can reveal the key. Then no one but the key's users can retire it.
- **Dealing and erasure.**
  - A corrupt holder of dealt keys that never reports them keeps the whole key at the dealer while the other three sign. It can also force new dealings, and no repair covers dealt keys ([section 4.3](../../specs/nunatak-stateless.md#43-import-by-a-dealer)).
  - One false report, which can come in each dealing, makes the honest holders of an imported key erase. If another holder is then replaced, a holder that stays and withholds its erasure report stops all signing until it is also replaced. If an honest holder cannot report alongside it, as while a write of its keys can still take effect, no new dealing of an imported key starts on any list until one of the two reports.
  - Once erasure orders have left, and until honest holders have stored the next dealing, only the dealer's store and its copies keep an imported key. A fault that destroys these loses it.
  - If one read of the dealer's record or of its note fails before the dealer has stored the string for outsiders, the job ends once the note is written, and an imported key stays at the dealer. If the dealer's process stops before this write has taken effect, the job continues at the next start. The caller then repeats its instruction, as after a crash, and an instruction that names a wrong or leaked link also says that the key has been revealed, unless the caller can rule this out (section 4.3).
  - Each write and erasure of the dealer must take effect before its step continues, or else its process stops. This write or erasure must not take effect after the next start.
  - A store can silently drop one write or erasure, or return an older or erased form that passes its check. Such a store can lose an instruction of the caller, and an outsider can then accept for use a key that has been revealed. It can also lose a void, and with it an imported key, or a drawn key that the dealer then gives out.
- **Interface.** The interface is that of ML-DSA.Sign, without HashML-DSA. The formatted message M' holds at most 65,536 bytes.
- **Passes of the coordinator.** The coordinator has no limit on its passes through the order unless `Coordinator::with_passes` sets one. As a result, a signing on which two parties withhold approval stays at `Status::Going` until the caller stops it.
- **No identifiable abort.** A failure identifies no party. A silent party costs one session per triple that contains it. A cheater that follows the protocol until the last step costs up to roughly one signing per such triple. It can also answer each request just before the timer expires, and ask for a replay in each round. It can restart its timer by up to 3 reports to `Coordinator::rekeyed` for the party outside the triple, with no failed triple. In a [run](../experiments/attacks-stateless/tests/signing-progress.rs), 5 sessions became 8 with a silent party and 16 with one that followed the protocol until its last step; late answers, replays and three reports failed no triple.
- **False and stale reports.** Some reports cost at most one failed triple per party that receives them: a false report in an honest party's name, or a stored report from another dealing or version or from before a new draw (`Coordinator::file_cookie`). Runs count 1 failed triple for one party and 2 for two ([progress](../experiments/attacks-stateless/tests/signing-progress.rs), [versions](../experiments/attacks-stateless/variants/signing-version-two.toml), [rules](tests/rules.rs), [rekeyed](tests/rekeyed.rs)). After this, the facts given with the report are recovered. Persistent false reports stall the signing beside a silent party, with no signature in 4 passes.
- **Unauthenticated requesters.** A party does not authenticate requesters. A request under 1 kB can take its cache, which costs a replay and no failed triple ([test](tests/links.rs)). In key generation the request Marks has one byte and draws a reply of 116 kB from a finished party ([test](tests/needs.rs), [run](runs/needs.txt)).
- **Rounds.** All rounds follow the message. A signing takes two or more sessions of 8 to 13 rounds, more at few attempts in each (see the [measured rows](../../benchmarks/designs/stateless-four.md)).
- **Wiping and stack.** Encoded keys, parties' encoded disks and the seed copy returned by `ext::identity` are wiped on drop. The caller must wipe its own copies of these, including the old block of any vector it lets grow, along with the seeds and secrets it passes in. Stack frames that may hold a secret are cleared by the calls of both kinds of Party, by `import` and `generate`, by the calls that read or write Keys or a Disk, by those of ext on an identity secret, and by the steps that copy fresh bytes or form a stamp. The remaining public calls, namely those of the coordinators and those the layout table lists for readers and tests, do not clear them. A coordinator keeps its fresh bytes in a box. Release builds use roughly 390 KiB of stack for each of `Keys::decode`, `Party::decode`, `import` and `generate`, and roughly 350 KiB for an identity signature ([test](tests/needs.rs), [run](runs/needs.txt) on aarch64).
- **Faults on the identity secret.** The identity secret is the seed of its key, and each start derives the key from it. Each identity signature is made twice from it, and is released only if both runs agree and verify under the key that the purpose names (for a coordinator, the key with which it started). The same fault in both runs (any persistent fault is one), or one in the first run and one in the comparison, is not covered: if it sets the key's nonce seed to a known value, such as zero, one signature gives the identity key, and together with one corrupt party the group's key ([reproduced](../experiments/attacks-stateless/variants/identity-faults.toml) in [experiments/attacks-stateless](../experiments/attacks-stateless/tests/identity.rs)). A refusal shows that a fault changed a value, so 256 single faults that each clear a chosen bit read this seed or the secret. A fault in the digest, which both runs read, gives a valid signature on other bytes. A party's store must have no other writer, since loads that pass or fail read it byte by byte.
- **Key generation.**
  - Key generation ends under an honest named coordinator only if honest answers arrive within the caller's round from some time on. Under this timer and the callers' duties, [a proof](../../proofs/stateless-progress.md#premises-on-key-generation) shows that it ends. The proof covers honest parties at draw 0 with no loss and one named coordinator that restarts finitely often and resumes after each other Failed. It holds outside the events that Theorem T5 excludes, with digests, stamps and counters of unbounded length and no bound on rounds.
  - A named coordinator that lies can end a purpose, also after it has read the key or been replaced. A coordinator that takes over before Q commits are written can stall. Runs reproduce these after the key was read, after a replacement and after a takeover ([ends](../experiments/attacks-stateless/variants/keygen-limits-choice.toml), [stalls](../experiments/attacks-stateless/variants/keygen-limits-stalls.toml)).
  - A copied or rewound disk can commit twice, which yields two ready keys for one purpose; a [run](../experiments/attacks-stateless/variants/keygen-limits-lists.toml) gave two ready keys in both cases.
  - A complaint reveals a KEM seed, so one fault in computation or unequal implementations can give a corrupt party the key. Single faults in a hello or a forward give the key with no complaint ([reproduced](../experiments/attacks-stateless/variants/identity-item-faults.toml) in experiments/attacks-stateless).
  - Void indices and resharing are not part of the specification, so four zero cubes (probability about 2^-47) end a purpose. After a change of the rules, stored keys still load, but purposes and disks of the old version are refused, so no restart or repair runs on them, and only a new key restores repairs.
  - Key generation uses ML-KEM with derived coins and revealed seeds.
  - For one purpose, generated keys keep the margins in gates given under Margin to within 0.1 bit. This holds if callers keep the eight duties, [as the proof reads them](../../proofs/stateless-engine.md#from-hidden-keys-to-the-signers), and leave no disk cloned or set back unreported ([the setting](../../proofs/stateless-engine.md#the-setting-of-key-generation)). With quantum queries, under a premise about SHAKE256, they keep the margins on rungs 1 and 3 while a coordinator tries up to 2^30 lists. At 2^64 lists, which no rule bars, these margins drop to -16.6 and -38.5 bits, unless KMAC is read as an oracle<sup>[estimated](../../security/margins-games.md#premises-that-move-a-level)</sup>.
- **Key tags and pairing.** The signing coordinator neither fetches key tags nor pairs parties: a triple with a member that lacks a set or a pair key fails until the key-generation coordinator has repaired that member, which `owes_repair` names ([specification, 14.10](../../specs/nunatak-stateless.md#1410-differences-from-the-design)).
- **New draws.** A new draw of an honest party can fail a triple that contains it, once for each member's report to `Coordinator::rekeyed` and in each pass until all members hold the new part. The facts under the replaced keys are then recovered. Until a report is in, an old cookie or MAC costs a failed triple when it is given.
- **Differences from the design.** [Sections 13](../../specs/nunatak-stateless.md#13-differences-from-the-design) and [14.10](../../specs/nunatak-stateless.md#1410-differences-from-the-design) of the specification list them.

## See also

[Measured rows](../../benchmarks/designs/stateless-four.md) and the [translation](../../lean/ties/Rust/NunatakStateless).
