# nunatak

Nunatak, implemented in this crate, is a protocol in which two of three parties produce an ML-DSA-65 signature that an unmodified FIPS 204 verifier accepts. Each secret is split into three pieces that add up to it modulo q, with two parties holding each piece.

While the message is still unknown, the third party deals a binary adder that rounds a shared nonce and its commitment. Three distributed proofs check every message of that adder. When the message arrives, the two signers open linear values under the dealer's tags and test them publicly. They release a response only when the signing loop of FIPS 204 would release one.

The idea is explained on [its own page](../../ideas/test-opened/nunatak.md). For the specification see [specs/nunatak.md](../../specs/nunatak.md), and for the security proof see [proofs/nunatak.md](../../proofs/nunatak.md). Most identifiers in the code are taken from proofs/nunatak.md. A table in `src/lib.rs` translates them to those used in the specification.

## Assumptions

The adversary may statically corrupt one party and may also control the network. For signing, security is based on the assumptions of [proofs/nunatak.md](../../proofs/nunatak.md):

- the unforgeability of ML-DSA-65 with t0 given;
- MLWE for the masks;
- the premise on ExpandA made in that proof.

The protocol machinery also counts on the following primitives:

- KMACXOF256 as a PRF;
- SHA3-512 as a collision-resistant hash;
- the KMACXOF256 digests, cSHAKE256 and the SHA3-512 that names a batch or a run, modelled as random oracles, with late preimages accounted for. These are the random oracles behind the coins of the batched proofs and of key generation, and behind their weights;
- cSHAKE256, run as a generator on fresh seeds, for the fresh strings behind the names of batches and runs and for the coins of ML-KEM;
- ML-KEM-1024 for pair keys;
- one-time MACs.

The rest of this section sets out the duties of the calling program. [Tables E to G of the proofs](../../proofs/nunatak.md#6-hosts-owners-and-reports) list each step of hosts, readers of reports and owners with its inputs and tests, and bind where this section is shorter.

### Approval and use of Party

- Approve each message in the calling program. At E2, `Party::approve` gets the roles, context and message from its caller, never from the coordinator's bytes, and binds them to the party's key and pair keys. Each approval permits one release. At E1, the arguments of `Party::sign` are the approval. `join` and `deal` also get the roles from the caller.
- Let an `Approval` exist in memory only. It carries both pair keys of the party that made it and so is as secret as the `Share`. Never store, log or send it, hand it only to the `Party` that made it ([rule (O5)](../../proofs/nunatak-aborts.md#1-the-claim)), and drop it after its release.
- Let the consent decide the `Party`. Call `approve` or `sign` on the `Party` that matches the list, job, party number and `Keygen::sid` for which the consent was given. When the `Party`'s `Share` is dropped, drop the consent and each approval with it. Do not keep a second share under a `tr` that is already held from a key generation or from another owner. These rules are needed for three reasons:
  - an import needs only pk;
  - a key generation with two corrupt peers can end under any pk;
  - no call reads the consent.
- Never run two `Party` instances on the same `Share` concurrently, and give one signature for each consent. A consent gets one call of `approve`, or calls of `sign` up to the first signature. Strike the consent on disk before the release or the signature goes out. Otherwise a second `Party` or a restart would each lead to another signature ([the attack](../experiments/attacks-nunatak/tests/consents.rs)).
- When a timeout occurs, call `Party::abandon`. It drops the nonces of the attempts in flight. It also drops the old nonces of a batch that has sent a body or, at E1, has had no answer to its plan. If the two signers no longer agree on what is ready, call `Party::discard` at both.

### Seeds, clock and copies

- Seeds must be fresh, uniform and secret.
- No pair of seed and clock may come twice, across restarts, restores and clones, since a repeat beside a corrupt peer gives the key. The clock must read higher at each start of a party than at its previous start, restarts included.
- When a run of key generation ends or stops, erase the fresh seed it used, and do not store or log that seed at any point.
- A live `Party`, `Listed`, `Bound` or `Keygen` must never be copied or restored. These types track what they have used in memory only, and a copy that goes on twice can leak the key. Keeping a `Share` is allowed, as is rebuilding a `Party` from it. A `Party` rebuilt this way has no batch at first.
- For the party's identity, `Listed::new` and `Listed::import` are given a secret of 32 uniform bytes. Keep this secret through runs and restarts, for as long as the identity lasts, and let no other party and no relay learn it. The party derives its seed by hashing, under this secret, the fresh seed, the roles, the party number and the three identity keys.

### Storage

- As soon as its run is over, write a `Share` out through `Share::encode`, and read it back only through `Share::decode`. The digest checked by `decode` binds each piece to its place. If a signer loads its two pieces swapped, a corrupt dealer gets the key from the signer's first message 3. If that signer is E2, its first release leaks the key.
- Authenticate the stored string with a key that lives apart from the store, and let nobody else write to the store.
  - The digest catches slips and faults, but a malicious writer gets past it. If a corrupt E1 can rewrite the `Share` that E2 has stored, it can move piece C, held by both signers, and read the key off the releases.
  - A tag keeps a false string from loading, but like the digest it does not stop a writer. Even with a tag in place, a writer that can see whether a load succeeds can work out the store's contents one byte at a time.
  - A refused load stops the host (the party with its calling program), and no program reads its store again, since a restart is one more load. The host may return only under new keys, since its counts and numbers would otherwise start again.
- Keep a stored `Share` secret, and erase or overwrite it in these two cases and no other:
  - when the owner that handed it over orders it;
  - when the caller's own operator says that the `Share` is false or retired.

  A `Share` leaves out the list, the job, the owner, any tenant name, sid and the last numbers. For an import, the number of the handing and the value of `Digest` for the owner are not in it either. Store them under the same authentication, checking it each time they are read. Restoring this store is never allowed.
- Make every write to the store all-or-nothing and durable, overwriting the old version, before the message it guards is sent. Never revert to the old version after a tag fails ([rule X8](../../proofs/nunatak-hosts.md#7-writes-words-and-handings)).
- Assign sequence numbers to the operator's commands, including consents. Each command specifies the host's identity key and is acted on only if its number is higher than the last one stored for this operator. Store the number in the write that files or carries out the command, before acting on it in any other way, or alone if the command is refused, and keep last numbers across strikes and erasures ([rule X9](../../proofs/nunatak-hosts.md#7-writes-words-and-handings)). A retry resends the same number as the command it repeats.

### Key generation: roles, binding and caps

Key generation also counts on the caller to authenticate one round, round 1. That authentication must be unforgeable under chosen-message attack.

- Give key generation its roles, and an import the dealer's bytes, from what the caller itself knows.
- `Listed::new` and `Listed::import` also take the public identity keys of three distinct holders, which the caller fixes before round 0 from what it knows itself, never from the network. The party holds on to them for `Listed::bind` (round 1). The crate refuses only empty or equal keys, so a caller whose links sign with ML-DSA also refuses [blank keys](../../specs/definitions.md#blank-keys). These keys and the identity secret are different things. `bind` feeds them into a hash along with the roles, the round-0 message the party sent and the two round-0 messages it received, and puts the resulting digest first in its reply.
- Authenticate the reply as a unit, in one authentication under the party's identity key, and never authenticate any other bytes that begin with the reply's label.
- Pass to `Bound::checked` (round 2) only two replies that have been checked completely under the keys the party was started with. The crate compares their heads with the digest it computed itself, but the caller's check is invisible to it.
- No authentication is needed for round 0. An example caller is in `tests/common/links.rs`.
- If a `Listed`, a `Bound` or a `Keygen` is still waiting when a timeout expires, drop it. After a few runs of key generation have stopped, give up. Two caps apply:
  - one cap reserved for stops that occur before the party's round 5 (until that round, the party has revealed nothing of rho);
  - an overall cap on runs that start on a list.

  Increase each count on disk before the first message of the round from which that count applies goes out. A count must never move back, whether through a restore, a loss or a later job. Put the messages that start a run under admission control.

### Import and reports

- Send a dealer's split of an imported key over private links. Each link must be authenticated at both ends, under keys taken from the record that each end keeps, and must keep past traffic secret ([the rule](../../specs/definitions.md#dealt-and-imported-keys)). The owner refuses a [blank key](../../specs/definitions.md#blank-keys) of a link. Put the list in an order that the owner and all three parties fixed before the handing.
- Derive the seed of every split, and the keys and coins that seal handings and reports, by hashing fresh bytes under stored secrets ([rule X10](../../proofs/nunatak-hosts.md#7-writes-words-and-handings)). Known bytes on the links open the dealt strings.
- Give each split a uniform and secret seed of its own, whose hash also reads the value of the owner's counter. The pieces are computed from the seed but also from the key and the list that the split takes, so a repeat on the same key and list gives the same bytes. A holder that receives those bytes under two numbers obtains the key ([the attack](../experiments/attacks-nunatak/tests/splits.rs)).
- Maintain a digest over all that the owner stores for a retry. Maintain a second one over the bytes a party stores before its run, with their owner, tr, the list, the number of their handing and the value of `Digest` for the owner. Verify each digest on every read, since the digest that closes the bytes covers just the party's number and the bytes.
- The owner runs separately from all three parties, and they must trust it. The openings of t verify no more than that A s1 + s2, computed from the sum of the pieces, yields the t in pk.
- Do not use a key until all three parties have reported. Any outsider that takes the key from the parties also waits for all three reports.
  - Each party reports under its identity key, using a label with which nothing else under this key begins.
  - The fields of a report, in order, are: the party's number; the three identity keys in order, each with its length; the job (generated, or imported and from which owner), preceded by a byte giving its kind; the name of a tenant (empty if there is none); pk; the run's sid; and a fresh 32-byte string from the reader. The owner and the name of a tenant are each preceded by their length.
  - The reader verifies its string and checks that the report under key i carries the number i. It compares the list, the job and the name of a tenant (and, for an import, tr) against the record it keeps, and checks that pk and sid agree across all three reports. If it serves several tenants, all three reports must come under one tenant's name. The string serves one question, and the reader drops it at a timeout. A run whose reports do not all come counts as a stopped run in the caller's cap.
- Record alongside the `Share` that all three reports were found, and request none of them again before signing. The party may report to an outsider or to the owner of an import only after this step. Any earlier report carries a different label, which no outsider accepts. A caller that passes the key on, or relies on it for others, also queries the other two parties, like an outsider.
- A party reports only after its `Share` is stored, and only while it still holds that `Share`. The one exception is a report of an erasure. Never erase or overwrite a stored `Share` in response to a timeout, to missing reports or to any message from the network other than an order from the owner that handed it over. A reader may already have all three reports.
- The owner of an imported key erases the split's seed, the dealt bytes and the key only once it has reports from all three parties. It follows the rules on reports, stored numbers, retries, addressed orders, reported erasures, new holders and old records that are set out in [the specification's duties of the caller](../../specs/nunatak.md#duties-of-the-caller), in [their tables](../../proofs/nunatak.md#6-hosts-owners-and-reports) and as rules X1 to X11 of [the model of hosts and owners](../../proofs/nunatak-hosts.md#1-the-model). These include:
  - the owner checks its copy of the key before every void and every order;
  - it computes the digests of its two keys once, in the act that starts its record, after testing the key against the public key's tr, replaces every copy that has no digests, and never computes one during a load;
  - each handing names the list of its split, and a party runs on it only under a job with this list;
  - it reserves the key of its links for this secret key only;
  - it erases both keys, along with all copies and any stored seed from which FIPS 204 derives either key;
  - it counts a report only on its own list;
  - a host accepts a handing only from the owner it has named for this key, and discards the keys of open handings upon an order.

  Without these rules, a stopped run or a stale report could lose the key, and a retry under a different party number, or after a slip, could leak it. This is also why the owner reopens the sealed bytes of each handing before they leave and compares them with the bytes that its record holds for the key of this link.

The crate does not build reports or store numbers. In this procedure it contributes only `Keygen::sid` (read before `finish`) and `hash::digest`.

### Admission

Put admission control and rate limits on requests arriving at the dealer and on joins arriving at E2. The dealer acts on a request only when both signers have tagged it. It is stateless, though, and answers each replay of a request.

## Building and testing

    cargo run --release -p nunatak --example demo
    cargo test -p nunatak --features cheat
    cargo bench -p nunatak --bench rows -- quick
    cargo run --release -p nunatak --example counts

The `cheat` feature brings in the hooks used by the tests with a cheating party (`tests/engine.rs`, `keygen.rs`, `binding.rs`, `checks.rs` and `exchange.rs`), plus one hook that changes a `Share`. When the feature is off, those tests are skipped. The demo, the bench, `ct.sh` and the vectors run the library with these hooks absent.

With the `parts` feature, the steps below `Party` (`adder`, `engine`, `online`, `proof`, `tags`) become accessible, and these steps keep no record of batches, nonces or attempts. `Party` is the only layer that makes sure a batch runs once and a nonce is spent once, so a calling program uses only `Party`, even in a build with `parts` enabled. The steps are reachable from crates built on them and from `tests/online.rs`, `wipe_compare.rs`, `wipe_signing.rs`, `wipe_steps.rs` and `wipe_tags.rs`. Both `cheat` and the crates that build on this one (nunatak-stateless and ogive) turn `parts` on, and the feature then applies to everything in that build.

`Plan` and `OldNonce` are named at the crate root. The `counts` example does long runs with batches of 32, and its report is in [runs/counts.txt](runs/counts.txt).

## Map

| Step of the specification | Code |
|-|-|
| Key generation, import (section 7) | keygen::Listed::{new, import, round, bind}, keygen::Bound::checked, keygen::Keygen::{round, finish, sid}, keygen::{split, relay, seal}; Share::{encode, decode} and the calls that read a Share, whose fields are private (store); Party::from_share |
| A batch: plan, request, the dealer's message (section 4) | Party::{plan, begin, join, ask, deal, dealt, exchange}; engine::{begin, request, request_tag, dealer, open_first, open_second} |
| The adder (section 4) | adder::{deal, Shares, Evaluator, dealer_part, signer_dealer, signer_peer}; pieces |
| The exchange and the check (sections 4 and 5) | engine::Signer::exchange; field::{Gf256, Fq11}; proof::{Prover, First, Second, accept} |
| Tags (section 6) | tags::{Chi, key_tags, combine, eta_tag} |
| Signing (section 6) | online::{start, check_start, answer, open, close, test, skip, skipped, finish}; Party::{approve, sign, cosign, signing, abandon, discard} |

Round 1 of key generation is shaped differently from the rounds after it. The replies of `bind` do not travel through `keygen::relay`. The caller sends them along with its authentication. `length` and `outbound` omit their head, which is 85 bytes long.

## Measurements

If attempts run one at a time, the [measured rows](../../benchmarks/designs/nunatak.md) show E1 at 104.7 kB per signature. Of that total, 47.1 kB is E1's: 26.9 kB before the message, 20.2 kB after it. The remaining 57.6 kB is what E1 relays for E2, and a direct link from the dealer to E2 makes it unnecessary. The dealer sends 61.3 kB, and E2 sends 59.1 kB. The `accept` row reads 0.154, while the design value is 0.152. Attempts are counted in it up to the one that is released.

The deployment measured by the bench has E1 coordinate batches and signing and relay the dealer's part for E2. In the rows for parties, E1 is counted in all of these roles. For these phases, the coordinator's rows show only E1. The relay is left out of the rows under `link = direct`.

From the second signature onward, the signers have, before each message, at least the supply of attempts named by the setting. A batch that a signature is still waiting on is counted as online.

Storage is counted in two rows:

- `store` is the key plus the names of the run's batches, at 64 bytes each;
- `store-pool` is the largest space that ready attempts, unspent nonces and the tags of their batches would occupy in packed form: 0.9, 0.5 and 7.0 kB each, compared with 1.7, 1.4 and 9.3 kB in memory.

The rows for key generation list its relay apart from the parties. Both the bench and the demo use ML-DSA-87 signatures to authenticate round 1 of key generation.

## Verification

### Refinement proof

In a build without the `cheat` feature, Charon and Aeneas translate every function ([translation](../../lean/ties/Rust/Nunatak)). Those in `src/ext.rs` (ML-KEM) are excluded and remain opaque. In the main translation `hash.rs` is opaque; it is translated separately, as are `store.rs` and the two lengths in `ext.rs`.

The refinement proof is in [Refine.Nunatak](../../lean/ties/Refine/Nunatak). It is split into Main, MainEngine, MainStore and MainPins and uses Lean's three standard axioms. It assumes the following limits:

- 64-bit words;
- messages to sign shorter than 2^29 bytes;
- identity keys under 2^30;
- parties that took part in fewer than 2^20 batches;
- all incoming messages under 2^30 bytes (2^40 in signing, but not in the games with real batches).

A batch or call that breaks these limits is not played, and there the claim does not apply ([the bounds](../../lean/BOUNDS.md#s32)). The samplers have a premise specific to them: each stream sampled by the engine, by key generation or by signing sooner or later produces a value that its rejection test keeps. If no value of a stream is ever kept, the model falls back to candidate 0, and the code would loop forever ([samplers](../../lean/BOUNDS.md#s30), [their premises](../../lean/BOUNDS.md#s31)). Second, SampleInBall reads at most 256 bytes of its stream ([the bound](../../lean/BOUNDS.md#s4)). Another premise is that each stream from which `coin_words` draws a coin holds a 32-byte draw of value 2^16 or more, since the code draws again until it finds one. Ogive's Coin is built on these words too. The coin-word premise puts no bound on steps or bytes, and when it does not hold the claim does not apply ([the premise](../../lean/BOUNDS.md#s56)).

Under these limits, two refinements are proved:

- signing (`online.rs`, `tags.rs`, `pieces.rs`, `adder.rs`, GF(2^256), and `Party`'s signing calls, `keep`, `forget` and `discard`) refines Nunatak's protocol;
- Nunatak.Engine is refined by the engine, the dealer's check and key generation.

The model has an ordinary game and a strong game. In the strong game on the code, a signature is considered given when the nonce of its attempt is spent, even if the attempt is dropped. In both games the model's bounds transfer to the code in two settings:

- The key and at most 2^20 batches are made ideally. The MAC of the link contributes a forger's advantage, or else a PRF term plus 2^-256 per test.
- Real batches are used, for fewer than 2^20 calls of the parties in total. The attacker is not shown the kind of abort of `dealt`, of `exchange` or of any call of key generation. The hedge and the hashes of a batch are idealised.

For the expansions, the refinement proof takes KMAC as a random function. The games from key generation on, the joined ones included, ask that no seed give a blank ML-KEM key ([premises](../../lean/BOUNDS.md#s43)). No game includes a rollback of a state, and none includes a `Party` restored from a kept `Share`; such a `Party` has an empty list of names seen. In the joined games, an honest party that is the only one to have kept a share answers no call, even if the other keeps one later. ML-KEM, timing, wiping, the compiler and the translators lie outside the refinement proof.

### Key generation in the proofs

The same limits apply to the following refinements:

- the private step `advance`, the digest and the digest's test are refined by `round`, `bind`, `Bound::checked` and `sid` (keygenBinds);
- `Listed::new` and `Listed::import` refine the step to an own seed that reads roles, number and list, which round 1 takes (keygenListed).

The games replace the digest that forms the own seed with a stand-in, as they do the draws. If round 0 is unauthenticated and each reply of round 1 carries an ideal authentication by its sender alone, key generation on these calls is the model's game with the digest of a run (boundCarried, boundSecure). Its bounds are counted once for every pair of runs and leave a collision of the digest as a term. There is no such game for the import.

On these links, the classical bounds from key generation to a signature are paid in one of two ways:

- for every pair of runs that the attacker may name, with the chance of a collision of the digest counted three times (pairedSecurePrf);
- once per run, for all but the terms of key generation (pairedSecureInstances).

The chance of a collision is the advantage of an explicitly written finder against the hash, and it is not quantified (clashFound). This result is subject to these conditions:

- the caller's authentication is ideal;
- each run makes new draws;
- a premise on KMAC's seed bytes is left unproved: no two keys give one seed's bytes at the name 0;
- signing is under the one named key.

`hash::sid` is treated as a random oracle for the names of runs and as a fixed function for digests and the names of pads. No term separates these uses.

Callers have the option of signing each reply of round 1 under long-term keys and one list of identity keys. The bounds then gain two EUF-CMA terms and one more collision of the digest, as means for non-uniform programs (signedSecure). These callers are written out in the game and do not appear in the crate. Links bound to their run pay once per run (publicSecure); the crate does not ask that much of its caller.

These bounds check the steps of the code, and no level follows from them. Under heuristic cost estimates (MLWE at 181 bits, solvers at 2^35 times the attacker's calls), they rise above 1 at 2^128 oracle calls from 1,366 calls that begin or join a batch in the ordinary game, and from 1,024 in the strong one (pairedLateRange).

### Executed witnesses and storage

With ideal key generation, at the zero seed and key, witnesses reach a verified signature in two cases:

- after ideal batches, including with each party corrupt;
- after one real batch that the network merely carries.

No witness signs after real key generation, and none plays a batch over the crate's links. Three theorems ([signedHosts, signedBudgets, signedAnswers](../../lean/ties/Refine/Nunatak/MainPins.lean)) prove three facts about the game on these links after an honest key generation:

- it passes every move after the hand-over to the host of batches and signing;
- it admits every network of under 2^20 calls;
- it lets an adversary with no bound on its work win after one call of `sign` that is answered, refused or does not return, if ExpandA ends and some signature verifies under the key.

The first and last claims hold up to the chance that one of the run's three decapsulations fails or that an honest signer may fail, on some of its coins, to sign its reply of round 1. No theorem puts a value on this chance for ML-KEM or ML-DSA.

The script `lean/ties/test/nunatak-run.sh` compiles the translation and runs the vector files for signing and key generation (vectors/nunatak.txt, vectors/keygen.txt), and the Lean version of FIPS 204's Verify accepts the signatures this produces. ML-KEM is implemented inside the test.

The refinement proof for `store.rs` establishes that:

- `decode` accepts exactly the strings that `encode` produces;
- short of a collision, a string that keeps a share's digest loads as no other share;
- each of the eight calls named after a field of a share returns that field.

No game plays a load. A writer who recomputes the digest is not stopped by it.

Every source change in [mutants.tsv](mutants.tsv) breaks a proof, whereas a changed comment breaks none. The claims and their premises are stated in [the Lean folder](../../lean/README.md).

### Tests

Each refusal is paired with a twin that passes on the same seeds. The tests cover:

- end-to-end runs against the unmodified verifiers, under each of the six role orderings and on an imported key;
- the adder, checked against the exact rounding;
- a cheating dealer;
- a cheating signer at every rule of the exchange, including a false half at any opening under a valid MAC;
- replays, and reuse of batches, nonces, attempts and approvals;
- false tags, MACs, responses and masks in signing;
- in key generation, false values, proofs, finals, openings, echoes, seals and imports, plus stale broadcasts, other identity keys and a signature that omits the digest;
- the approval limit, tested through an import built only from pk (`tests/second.rs`);
- corrupted bytes of a split, and what their digest protects (`tests/handing.rs`);
- two E1 processes on one nonce (`tests/twins.rs`);
- signing vectors, including ones with two attempts at a time, and vectors for key generation and import.

Campaigns of altered messages stop after 20 seconds, so a default run tries a part of the cases of `tests/exchange.rs` and a small part of those of `tests/hostile.rs` (`HOSTILE_SECONDS=0` runs all). In `tests/keygen.rs` they also require each change that they try to be refused.

### Wipe tests

The wipe tests look for secrets left behind in memory.

- `tests/wipe.rs` and `tests/wipe_signing.rs` scan the heap blocks freed by a step, within limits stated in their comments. They search for pieces of the key and for values from which such a piece follows, including responses that never leave and sums of responses.
- `tests/wipe_moves.rs` applies the same search to own seeds, pair keys, dealing digests, salts and seals, with a caller that moves and drops key-generation states, shares and parties.
- `tests/wipe_compare.rs` works without a list of secrets. It plays proofs, batches, key generation and an import twice, on different seeds. Each one is run both to completion and until it stops on a lost message, a failed MAC or, in key generation, four false values under a valid MAC. The test then requires the freed blocks to differ only in:
  - addresses, names and messages as sent;
  - pk and t0;
  - decoded encapsulation keys;
  - up to seven bytes per block.
- `tests/wipe_stale.rs` marks the stack before every batch or signing call other than `plan` and `discard`, and before `Party::from_share`, `Listed::new`, `Listed::import` and round 0. It then checks that no freed block contains 16 consecutive bytes of the mark. Shorter runs, padding for example, are allowed.
- `tests/wipe_stack.rs` inspects the stack after `begin`, `join`, `approve`, `abandon` and `discard`.
- In honest runs, `tests/wipe_frames.rs` counts the bytes, apart from the public matrix, that three kinds of call leave on the stack:
  - the remaining `Party` calls on secrets;
  - key-generation calls other than `relay` and `sid`;
  - store calls.

  The allowance is 130 bytes, or up to 1,300 when a state is moved by value.
- `tests/wipe_steps.rs` repeats this for a caller that drives the steps of `engine` and `online` directly. Apart from public values and addresses it tolerates 64 bytes. It tolerates no run of 8 consecutive bytes from a pair key, a signing MAC key, a tag or a tag's mask.
- `tests/wipe_tags.rs` checks that `tags::key_tags` leaves no sum of products on the stack.

In [tests/mutants.tsv](tests/mutants.tsv), most rows remove one wipe or, where the type has to be kept, free a copy that was never wiped. The remaining rows remove a check, open a private module or change a test over a list. Every row makes one of these files fail. Separately from these rows, the file lists wipes that no test detects:

- some that clear single values on the stack;
- four that clear frames also cleared by another call, or frames in which a step leaves no value;
- some already covered by another wipe or by an earlier write of zeros;
- some that no run reaches;
- some acting on values that leave in every run.

### Constant time

`ct.sh` runs under Valgrind on x86-64 and x86-64-v3. It traces the paths of an honest run of this crate (`examples/ct.rs`, with attempts run serially) and finds no secret-dependent branch, index, division or overflow test. Time shows how many candidates the samplers refused, which reveals nothing of the values kept.

## Limits

- A run's digest shuts out old messages only so long as starts are new and seeds are kept secret. The leak of an honest party's own seed for one run, or in some cases of an ML-KEM secret derived from it, lets a corrupt party get hold of a whole key in four cases, all listed in the specification ([the attacks](../experiments/attacks-nunatak/tests/keygen_seeds.rs)):
  - the other honest party reuses both its seed and its clock, or is rolled back to a state saved after round 0 or 1;
  - the first reuses both, or is rolled back to a state saved after round 0;
  - the first reuses its seed with a later clock;
  - the first dropped out after round 1, and the other is still waiting and has not timed out.

  In an import, the other party stores a share only upon an echo that came from the first party itself. With a share of that kind, the corrupt party learns the key at the first batch that an honest party deals, with no approval, or at its first signature.
- The digest and the parties' own seeds, hashed over the list, are the sole binding between a run and its holders. Neither sid nor the pair keys nor a `Share` refers to an identity key. None of a party's calls validates the pieces of an import against the list that the split read. In consequence, nothing guards a run on a list whose peers are all corrupt. An outsider can end up with a share of a key that two parties with a correct list hold, or one of those two parties can end up with a second share and all three pieces ([the attack](../experiments/attacks-nunatak/tests/keygen_peers.rs)). Names that the caller gives a run do not enter the digest, leaving the network to decide which waiting runs on a given list are matched.
- Any two parties collectively possess all three pieces of the key. A batch is bound to one pair of signers and its roles.
- Each batch needs the third party. [proofs/nunatak.md](../../proofs/nunatak.md) describes repair, refresh and three-message signing, none of which this crate implements.
- In an import, silence does not single out a culprit. A cheater that holds back a report leaves the key at the owner, or prevents it from signing until this party is replaced. A departing holder that no order reaches goes on sharing the old split with a cheater that falsely reports its erasure (section 7 of the specification, Limits; [the cases](../calc/variants/nunatak_hosts_limits.py)).
- Key generation guarantees neither agreement nor fairness. A party that has seen rho and t can quit and start over until the key is to its liking ([the attack](../experiments/attacks-nunatak/tests/keygen_ends.rs)). proofs/nunatak.md makes no argument that the hedges of key generation hold up when the honest parties are cloned.
- Any FIPS 204 verifier accepts the signatures, but the coefficients of z are confined to [-524,076, 524,077], a narrower range than the sizes up to 524,091 that FIPS 204 allows. This leaves out 29 of 1,048,183 values at each of 1,280 coefficients, so about 3.5% of the signatures a FIPS 204 signer would output are never produced. Near the ends of that range the masks also make values sparser, so the signatures are distinguishable from a FIPS 204 signer's. A signer can walk away after seeing a response.
- Aborts are not identifiable. From a failed tag, MAC or proof, even an honest party learns only that one of three things happened: one of the other two lied, the network altered or injected a message, or the callers disagree on an input (say the message or the share). Following a false round-0 message from any source, `Bound::checked` rejects a reply that an honest party signed correctly.
- The network can mount denial of service at low cost:
  - Altering one byte aborts all attempts in flight, or the batch under way, and the nonces they use are lost with them.
  - The network can leave a nonce or an attempt free at E1 but not at E2. The next plan or set to name it fails, and E1 throws away the other nonces in it.
  - Losing one start strands an attempt and its batch's tags at E2 until `discard`.
  - Tampering with the last message of a batch leaves E1 with a batch that E2 never kept, and until `discard` each attempt of that batch ends in a failed session ([the attacks](../experiments/attacks-nunatak/tests/stalls.rs)).
- Adding an item to one of E1's messages, or dropping a release, can spend E2's approval with no signature to show for it. Until it is dropped, an approval stores a copy of its maker's pair keys. Any `Party` with that key and those pair keys can use it. When a corrupt E2 releases two attempts in one message, E1 outputs only one signature, for the last of them.
- Each batch a signer has run leaves 64 bytes in its storage. The state that a corrupt E1 can force on E2 takes in unused batches and all that an open session holds. Its sole bounds are three: the caller's rate of `join`, its `abandon` at a timeout and its `discard`.
  - No MAC protects a plan, and `join` takes one from any sender and stores the session.
  - A replayed request to deal and a refused `exchange` likewise leave the session stored, and a refused `cosign` leaves the batch stored.

  In view of this, at E2 only a successful call of `cosign` or `exchange` may restart the caller's timeout of the session or batch ([the attacks](../experiments/attacks-nunatak/tests/batch_limits.rs)).
- The dealer's signing tags are checked at dealing for their form and not their values, so a corrupt dealer can make attempts end in `Tag` aborts that appear to be the honest signer's fault.
- Zeroization is best-effort, and it reaches the following:
  - On drop, batches and signing zeroize their keys, pieces, shares, tags and transcripts. They also scrub the stack of each `Party` call in the map above, apart from `plan`, which reads no secret. This means a batch needs about 400 KiB of the calling thread's stack in release, and more in the test profile.
  - `ct.sh` enumerates the freed blocks of batches and signing, which hold messages as sent or received, and in the dead frames it reads, which are not those of `approve`, `abandon` and `discard`, it finds no secret. It also monitors E1's calls, `split`, `Listed::new`, `Listed::import` and `Party::from_share`, the last of which needs 450 KiB of stack.
  - Key generation and an import zeroize all that they free, with the exception of messages as sent, names, rho, pk, t0 and decoded encapsulation keys.
  - None of `Keygen`, `Share` and `Party` zeroizes t0, not even an imported key's, as the claims grant the key's t0 to the attacker.
  - A `Listed`, `Bound`, `Keygen`, `Share` or `Party` stores its secrets in boxes and vectors, so that moving it leaves no copy of them behind. Padding and unset parts of a value can still carry bytes that lay on the stack ([wiping](../README.md#security-considerations)). Seeds are passed by reference, and zeroizing the caller's copy falls to the caller.
- Portable GF(2^256) arithmetic slows the check: the busiest party spends around 87 ms of CPU time per signature, measured over batches of 16 attempts and counting the supply that each run leaves unused (`cpu-party` in the rows).
