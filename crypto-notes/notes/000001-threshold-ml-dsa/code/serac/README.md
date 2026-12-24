# serac

## Overview

This crate is an implementation of [Serac](../../specs/serac.md), a scheme in which an honest majority produces standard ML-DSA-65 signatures for the unmodified FIPS 204 verifier. For the design, see [the idea page](../../ideas/test-hidden/serac.md). For the proofs, see [the theorem on the signer](../../proofs/serac.md) and [keys and noise](../../proofs/serac-keys.md).

While the message is still unknown, every holder runs three kinds of batch on [the seed-based engine](../seed-engine/README.md):

- shared Gaussian *nonces*;
- *kits* for the secret single-scalar test;
- *attempts*, which round a hidden commitment with the help of the cores from [nunatak-cores](../nunatak-cores/README.md). Each core is a shared uniform vector hiding the low part of the commitment. Its *blocks* are opened in stages.

The term *items* covers nonces, kits and blocks together. An attempt's *view* is a digest of everything that attempt has revealed. Once the message arrives, $`\mathbf{s}_2`$ is hidden by a public window and $`\mathbf{s}_1`$ by the test. Opening the response requires keys derived from a correct view and a passed test.

Serac has two kinds of keys. In the first, $`f+1`$ of $`2f+1`$ holders sign, while the remaining holders leave padded products, called *deposits*, with the coordinator. In the second, $`2f+1`$ holders sign, and if $`3f+1`$ holders prepare, a single message carries $`f+1`$ gates on [*slots*](../../ideas/across/seed-engine.md#packing-with-spare-parties).

Enabling the feature `sealed` lets a key use [the sealed form](../../specs/seed-engine.md#12-the-sealed-form), which tolerates cloned processes provided that one holder in key generation and one signer of each batch are never corrupted, cloned or restarted on old bytes (proofs [on Keccak streams](../../proofs/serac-resets-as-specified.md#23-the-theorem) and [on AES streams](../../proofs/serac-streams.md#7-other-games-and-forms), for keys generated without a dealer and under duties of callers).

## Running

    cargo run --release -p serac --example demo
    cargo test -p serac --features lab
    cargo bench -p serac --bench rows -- quick
    cargo bench -p serac --bench rows -- quick guards=yes
    CT_EXAMPLE=sealed bash ct.sh serac
    cargo run --release -p serac --features lab --example plans
    cargo run --release -p serac --features lab --example streams
    cargo run --release -p serac --features lab --example stream_caps
    cargo run --release -p serac --example longer -- shape=1
    bash check.sh reference serac-tables

By default the features `instruction` (the processor's carry-less multiplication) and `sealed` are on. `check.sh` additionally tests the crate built without `sealed`. Built that way, the crate refuses sealed keys. Turning on `lab` lets tests omit rules, supplies a lying coordinator and exposes the single steps publicly. The feature `whitened` turns on the engine feature of that name, under which plain set-ups, but not sealed ones, are admitted on [whitened streams](../../specs/seed-engine.md#13-whitened-streams). The same holds if another crate in the build enables it.

The benchmark measures the steady state and values each nonce and kit at the average cost of its batch. The `accept` row gives the share that signs among the attempts made up to the one that signs. For the first kind, kits are counted by complete pools only: the kits of all pools in a run except the last, spread over the nonces that name them. Short runs such as `quick` undercount kits, so for the first kind [the stored rows](../../benchmarks/designs/serac.md) use `batches=24`. Under `lab`, the `plans` example works out bytes and rounds from the built programs, 17 of 25 among them, but runs none of them, and `streams` and `stream_caps` measure how much these programs read from the long streams of one seed. The `longer` example performs long runs on fresh keys, recording bytes and the rates of the test and of the format. [runs/](runs) holds the reports.

## Code and specification

| Step of the specification | Code |
|-|-|
| Profiles, shares and a dealer's key (section 2) | profile, key, dealer |
| Nonces, kits, deposits, Open and Answer (sections 3 and 4) | tables, nonces, kits, items, deposits, answer |
| Attempts (section 5) | order, noise, attempts |
| Signing (section 6) | Party::sign, sign, view, release, Coordinator::{begin, round, resume} |
| Rules on items (section 7) | pool, Party::{salt, join, step, verdict}, Coordinator::{lacks, ask, request, batch, passed, fail} |
| Key generation (section 8) | keygen::{Keygen, Host} |
| The sealed form (section 10), under the feature sealed | sealed, Keygen::{sealed, finish_sealed}, Party::admit_signers |

## Assumptions

The adversary statically corrupts at most $`f`$ holders, and the coordinator may lie. The proof reduces to key-only forgery against standard ML-DSA-65, where $`\mathbf{t}`$ is given and the hash is modelled as a random oracle. Everywhere else in the protocol, KMACXOF256 and cSHAKE256 are treated as random oracles, and pair keys come from ML-KEM-1024. Where a set-up picks AES-256 for long streams, as the demo, most tests and the benchmark do, AES-256 is assumed to be a pseudorandom permutation and contributes a term (see Limits). Honesty is assumed of a dealer of the key, **and equally of a dealer of the set-up or of its pair keys,** because such a dealer can read a generated key from the request with nothing else, and a dealt key from one batch of nonces. The obligations that the engine places on set-ups are assumed to be met, and the long-term ML-KEM keys have no use besides set-ups of the engine.

The caller's obligations come next.

### Approvals and fresh bytes

See [the specification](../../specs/serac.md), sections 6 and 7. The caller

- creates each Approval itself, for one set of signers, out of the group of the share whose own report names the key, profile, holders and origins it approves for (a group received from another party may belong to another list; [the engine, section 7](../../specs/seed-engine.md#7-set-up)), passes it in on every call to `Party::sign`, and, on revoking the approval, calls `Party::withdraw`;
- provides fresh, uniformly random bytes to `deal` and, except in the sealed form, to `salt`, `join`, `take` and `Keygen::new`, with each set of bytes going to one call, and erases them once that call is over (for plain keys, the only bytes that `Party::salt` refuses are those of its previous salt).

### Bounds and totals

Details are in [the specification, section 9](../../specs/serac.md#9-beside-the-proof). The caller

- limits the attempts and kits that it joins under all its keys to $`2^{68}`$ (it finds both in the requests, and it may skip counting kits if it stops at a total $`B`$ of at most $`2^{58}`$ batches), because no approval is needed for a batch, and, under any one key, its attempts to $`2^{67}`$ and its releases to $`2^{65}(T-f)/(N-f)`$, which is not below $`2^{62.6}`$ on any row. `Party::used` tracks both starting at `Party::new`, and the persistent totals are kept by the caller;
- tracks the batches that it joins under all its keys, and the runs of key generation, in one persistent total (`Party::batches` covers the batches of one Party), and joins no more once that total reaches a value $`B`$ chosen in line with the terms it accepts (section 9), because the bound is a sum of terms over these batches (see Limits); on AES streams and keys of the second kind the terms count $`64B`$ releases, unless it also caps its new nonces over all keys;
- saves the totals of a Join before handing the request to its Party, and the total of releases before the message is sent, and takes no step that a total counts while that total is missing or fails its test ([whole steps](../../specs/definitions.md#whole-steps));
- calls `Party::abandon` and `Coordinator::fail` if a batch times out or a holder fails to pass, and calls `discard` at every holder and at the coordinator once they disagree about what is held, or once `Coordinator::request` continues to refuse at the bound on items even after a new call for salts and for a smaller batch (see Limits);
- calls `Coordinator::resume` or `begin` once answers in signing have been lost or refused, and never presents such an answer as an empty one.

### Keys, the dealer and the store

See [the specification](../../specs/serac.md) (sections 2 and 8) and [the steps of a deal](../../proofs/serac-keys.md#5-the-steps-of-a-deal). The caller

- passes to `take` and to both entry points of key generation the holders' ML-KEM keys from the caller's record;
- chooses the Keys itself, and takes the profiles that it supplies from its own record;
- calls `dealer::take` with the digest of the dealer's authentic key and the names of all keys that it has stored, including erased ones whose Keys it still keeps, and the names that it has listed for this dealer at instructions to erase, refuses the string unless the kid that `take` forms is the one that the dealer named beside it (no call checks this), and calls `take` and `Keygen::new` with the public key of the set-up's dealer from the record it keeps, or with none for a run;
- accepts `Known::dealer` from the link and a string only if this is the dealer that its record names; never names a holder as the dealer; and receives the string over a private link that authenticates each byte, as the string's digest is unkeyed;
- stores `share` and `kid` in one operation, and replies to `Used` with a report only if `dealer::holds` passes on the same digest, the stored share under this kid, its keys and the string;
- adopts one form of streams for all set-ups and, where it holds no share, checks this form in fresh reports on the set-up from all holders, as the bounds on AES, plain or whitened, and the ones for quantum queries are stated for one form; when the streams are whitened it assumes AES-256 to be an ideal cipher;
- bounds the runs of key generation and the calls of `deal` by a stored total that it raises before submitting the request or before the deal draws (each doubling costs a bit), and discards a `Keygen` that times out;
- reads the public key off the share it holds, sends `Share::report` only once the share is stored, and uses the key only after all holders have reported the same on authenticated links. It compares the profile, the holders and both origins with its own record, and confirms that each of the $`N`$ reports names the `kid` and `tr` of this group;
- waits for the dealer's clearance of a dealt key (section 2);
- never erases on its own a stored share or the Keys that it has admitted, and, when the dealer that the share's origin names instructs it to erase a share, does so only for the kid that the instruction names;
- maintains one record for each public key, and files by kid the shares, the approvals and the counts of attempts and releases;
- as a dealer, calls `dealer::deal` with the terms from the reports on the set-up, after checking that they are equal in all $`N`$ and name its version of the engine (no call checks this), and never with the terms from its profile; with the holders' ML-KEM keys from the record it keeps; and with the digest of its own authentic key;
- as a dealer, observes the obligations of section 2 and of the steps of a deal: the first $`N`$ reports of one set-up with its origin, checked against its own record; one send on each private link, durably recorded first; the digest of `dealer::handed`, which each holder forms from its share as read from its store and sends with its report, only to the dealer and over the private link, where `dealer::matched` checks it and a mismatch counts as a refusal; one digest over all that it stores for a deal, checked at each read; and erasure of the key, fresh bytes and strings in the same write that stores its clearance;
- as a dealer, records a kid as dead before the instruction to erase it is sent, and never clears a dead kid;
- fulfils its part of [the nine rules on deals](../../proofs/serac-deals.md#1-model-and-rules): whole writes that test each part that they copy, no secret in any temporary file, journal, swap or dump, and secrets on storage that is not overwritten in place only under keys in a slot that is ([the rule on erasure](../../specs/definitions.md#erasure)), a digest over the key of its links, a note whose form is fixed, counts of deals and of handings that it increments first, a final act erasing the secrets of all deals and each seed, hashed bytes for a deal where fresh ones might be known, and the statement of its operator;
- as a holder, writes whole, joins no batch under a dealt kid until it has stored the dealer's clearance beside the $`N`$ reports (a call of `take` is not enough), disregards any instruction to erase on a kid whose valid clearance it has stored, and honours an instruction to retire only from its operator and only if it designates each share that the holder then stores on the set-up or line as retired or as void, and designates none that has a clearance as void, and then ends and, following the rule on erasure, erases everything that [section 7 of the engine](../../specs/seed-engine.md#7-set-up) names;
- as a holder, honours the obligations of section 2 on the dealer's instruction, including for a string that it never accepted;
- never clones or restores a Party or a Keygen (the sealed form tolerates some clones);
- keeps Share and Keys secret, and authenticates Keys, and Share together with its group, under a key kept separately, since a different $`\rho`$ under one kid reveals the signing key ([attack](../experiments/attacks-frazil/tests/serac_more.rs); [specification, section 2](../../specs/serac.md)); and uses the signing key in no other form, whether plain or sealed. The caller must be the only writer to the store, because a false store can be loaded, and blind writes used together with loads can read it, even under a tag.

### The sealed form

The details are in section 10 of [the specification](../../specs/serac.md) and in [the engine's sealed form](../../specs/seed-engine.md#12-the-sealed-form). For sealed keys (`Profile::sealed`, `Keygen::sealed` and `finish_sealed`), it falls to the caller to

- fulfil the engine's obligations for this form;
- choose the sets of signers outside the protocol and pass them to `Party::admit_signers` at every holder;
- create one `sealed::Process` at each start, and read all Keys through that process;
- put a clock, or a counter that no restore rolls back, into the bytes for salts (all its processes share such a counter, which is read and raised on disk in one act before the draw);
- keep each of the totals above, and a total of releases, once for all its values, starts and processes, where no restore rolls them back;
- pass to `finish_sealed` the names that the process holds or has held.

With such keys alone, the bytes for salts may be known and may repeat inside one process (a restart on repeated bytes is in effect a clone), and `join` does not read its bytes. Clones are tolerated if one honest signer of each batch and one honest holder of the key generation keep its name, views, items and attempts in one process only, for all time, and if their stores are never read afterwards (see Limits).

## Verification

The crate is translated by Charon and Aeneas (`bash translate.sh serac`). [These theorems](../../lean/ties/Refine/Serac/Main.lean) establish that the crate computes [a Lean form](../../lean/ties/Refine/Serac/Statement.lean) of the specification, for the plain form and for the sealed form alike. The vector files are replayed on the translation (`SeracRun` is among the tests of the ties).

| Rust | Theorem | What it says |
|-|-|-|
| `profile`, `key`, `dealer` | `stored` | Readers return on all bytes with the one value that has them, or the stated refusal. The key test is the model's, and the dealer gives the stated shares. `holds` passes just on a whole string that gives the kid under the named dealer and holds the number and vectors of a share that fits its keys. It reads the group through kid alone. `deal`, `take` and both starts of key generation test the keys against the caller's ML-KEM keys and dealer, and `matched` passes just on a whole string that gives the digest of `handed` at the number of the link. |
| `view`, `sign`, `deposits`, `answer`, `release`, `sealed` | `messages` | Tests, messages, seals, Check and the openings of a release are those of sections 4, 6 and 10, with the model's window, filter, verdict and T(c). |
| `Party`, `Coordinator` | `holders`, `coordinators` | Each call returns on all bytes with the stated reply, refusal and state, where the calls of a batch and the draws of a release are taken as they return. The coordinator gives a signature only after Verify of FIPS 204 has passed it. |
| `tables`, `noise`, batches, `keygen` | `batches`, `generates` | On true gates, circuits compute the model's wires, and tables draw its masses. Programs, guards, values between rounds and outputs are those stated, where the engine's calls are taken as they return and find what they read. |
| all public calls along a run | `sources`, `joined`, `history` | Under laws on AES and alignment, while streams hold enough good strings and caps have room, with no restore from a copy: in each state that calls reach from `new` on any bytes, each call returns and the premises above on batches, relays and draws hold. The keys and blinds of a release are the stated sums over sets. No list of items, kits, pools or attempts at a holder holds a name twice. If the last digests of batches differ, a name that has left its list never comes back, the first count is that of the attempts joined, the second is at most the number of nonces that left in signing, and equals it until a Check is false, and the count of batches is that of the batches joined. |
| the Lean form alone | `rules`, `honest` | Each item leaves the lists of held items in the step that it serves, each step is sent once and on one message, and, if each attempt in flight lies on its chain of digests (not shown along runs), pads and tags between signers are a step's own unless the hash collides. That the attempt in this last clause is the one whose step is sent once is not shown. The coordinator takes off the seals that signers with matching keys put on, if it holds their digest and step, which is not shown. On honest points the replies are true, and a release opens if the verdict passes. That batches give such points, or that a signature forms, is not shown. |
| the Lean form and [the model](../../lean/MoulinCores/Main.lean) | `modelled` | A signer's messages after the message, before their seals, are those of the model, a stage less its public term, when streams answer its tables and drawn values are its points. Join, Pass, Fail and the entries of signing are calls that the model's book accepts, if the book holds the request at Join and the engine meets the conditions of a pass. Rounds of batches, deposits and the model's test of tags are not matched, that its further tests admit a release is not shown, and no claim gives one table for a whole run. |
| the Lean form alone, [further claims](../../lean/ties/Refine/Serac/Bounds.lean) | `called`, `distinct` | Weights, wraps, locks, the name of a release, the keys of an answer and hand pads are read from named calls of the hash and of the keyed function. Different uses make different calls, no use of the hash meets a call for the digest of a view, and no hand pad meets a stream of pads. That values read from a uniform stream are uniform is not claimed. |
| the rows and the model | `instances`, `bounded`, `onPrinted`, [`asCoded`, `crossed`](../../lean/ties/Refine/Serac/Groups.lean) | Each row, with its chains for blocks and for noise, meets the premises of the model's bound on messages over ideal batches, which so holds at the code's rings, weights, windows, openers and noise. The model's instances on its engine at 17 of 25 and 5 of 9 have the code's profile, chains and order of dealers. With up to five signers the instance has the code's groups (one place, or up to three at 5 of 9) and blocks. At 7 of 10, 9 of 13 and 17 of 25 the code's groups cross blocks with different openers, which the model does not admit. There the bound does not cover the code's lift from coins that blocks share, and the proof of the instance gives each place its own group. |

The theorems assert that the code follows a Lean form of the specification. No game is run on the code, so the model's bound at the code's numbers ([`bounded`, `onPrinted`](../../lean/ties/Refine/Serac/Bounds.lean)) ties numbers and no runs. Since that bound counts an attempt as a test as soon as one honest signer releases, its $`2^{65}`$ tests require [a cap on nonces](../../proofs/serac.md#verification-in-lean), or a lower cap on releases than the duty above. The instances on the engine also count attempts and requests over all parties; $`2^{53}`$ batches at each caller keep the caps on tests, attempts and requests. No claim speaks to what a seal hides or to what a clone of a holder can do. The theorems give no guarantee that a batch passes or that a signature results. [The theorem on the signer](../../proofs/serac.md#5-the-theorem) is about the model, and [section 9](../../specs/serac.md#9-beside-the-proof) of the specification lists where the code departs from the proof.

The theorems take as hypotheses 64-bit words, keys on all sets, and draws that find enough good strings. In detail:

- Each draw of a call must find a good string somewhere in its stream.
- A stream of pads is read only in its first $`2^{56}`$ bytes.

If a draw by the dealer or by the engine never turns up a good string, the theorems have nothing to say ([bounds](../../lean/BOUNDS.md#s49), [pads](../../lean/BOUNDS.md#s48), [draws](../../lean/BOUNDS.md#s51), [engine](../../lean/BOUNDS.md#s57)). SampleInBall reads 256 bytes in both the code and the Lean form, so the theorems have no premise about it; where these bytes run out, the attempt ends ([challenge](../../lean/BOUNDS.md#s4)). In that situation the game of `bounded` keeps a lighter challenge ([in the game](../../lean/BOUNDS.md#s3)). `history`, `rules` and `modelled` have one hypothesis more: the final digests of batches differ. In either form this hypothesis can fail when the input of a salt repeats (a repeat can also revive old values under new names) or when a Party is cloned or restored (sections 7 and 10 of the specification). AES, ML-KEM and the noise streams enter as external calls, and the claims hold for each choice of the hash functions.

The build that the theorems concern has `sealed` enabled and computes the carry-less product in software; the default build uses the processor's instruction instead. The theorems say nothing about builds without `sealed`; the features `lab` and `whitened`; the parts that the flag `lean` omits (wipes, and the tables that moulin-core builds on first use); Keccak with eight lanes; the compiler, the translators and the models of the standard library; or allocation, timing and wiping.

## Tests

Tests run batches that belong to the crate, and in the plain form they usually use a dealt set-up and key. A *twin* of a test repeats its run with the rules that prevent the lie switched off (under `lab`), with no lie, or with the lie told to all.

- Signing under three standard verifiers, and keys, nonces and kits compared with their values in the clear. Key generation and signing at 17 of 25 happen only in the benchmark and in an ignored test, which takes hours of processor time.
- Mutants: each change marked kill in [mutants.tsv](mutants.tsv) breaks a proof, and the ones marked pass break none.
- Lies of the coordinator and refusals, including those in key generation, each with a twin. Most of them run at $`f=1`$ and at $`f=2`$.
- Hiding by pads, wraps, blinds and the test, compared with what is visible when they are absent. For key generation, the tests check that $`\mathbf{s}_1`$, $`\mathbf{s}_2`$, the two masks of the test and $`\rho`$ change at 3 of 4 when the seed of any one set changes, that the high trits are not any shift of the low ones, and that the masks cover their ranges.
- Checks that pads differ across steps, blocks, attempts, releases, keepers, places, items, batches and pools, that wraps and locks read all of their keys, that the weights of a release vary with the view, and that each attempt of a batch and each part of the noise has streams reserved for it. These tests run at 2 of 3 and 3 of 4 (for blocks, 5 of 7). The pad tests compare the first values of each part with one another and with the pads stated in the specification. The tests also recompute views, locks, the keys of Answer, four weights of a release, hand pads, seals, the seed of the noise and the digests on keys and shares from the text of the specification, which makes a change to any one label of this crate fail a test on top of the vectors. For some other choices, for instance the order of a dealer's stream after its salt, the vectors are the only pin.
- Campaigns of modified messages, cut off after 20 seconds, in which they reach a small sample of their cases (`HOSTILE_SECONDS=0` runs all).
- The sealed form: signing, refusals, draws, and attacks by clones (blocks under five challenges, the masks of a pool, a star on two views, new noise). Against the plain form each attack succeeds, and against the sealed form it fails. If seals read no tag, the first three succeed too. They run at $`f=1`$ on set-ups and keys made without a dealer, and those on blocks and on noise run at 5 of 5 as well.
- Wiping, at 2 of 3 and 3 of 4 in both forms: freed blocks hold no piece of a set-up, a key, an item or an attempt, and the calls of a holder and of a dealer leave no secret on the stack. Any change to wiping listed in [tests/mutants.tsv](tests/mutants.tsv), a different file from that of the mutants above, makes one of these tests fail ([wipe.rs](tests/wipe.rs)). The search does not look for messages before their seal, the point of D, the own terms of tags or the fresh bytes of key generation.
- Vectors, which this code generates. Tables, window, the bound on challenges, key test and rows are compared with their definitions, and [a second program](vectors/make.py), launched by `check.sh reference serac-tables`, generates only the tables.
- On x86-64 and x86-64-v3, at 3 of 4 and 2 of 3, `ct.sh` detects no branch, index or division on a secret anywhere from key generation to signing, and none in the sealed form (`CT_EXAMPLE=sealed CT_FEATURES=sealed`). This verdict holds for builds with the flag in the workspace's `.cargo/config.toml` ([the code's README](../README.md#how-do-i-run-it)).

## Limits

- Any $`f+1`$ shares reveal the key. The Keys of $`f+1`$ holders do the same when combined with either the request of its generation or one recorded batch of nonces ([attack](../experiments/attacks-frazil/tests/serac_more.rs); [specification](../../specs/serac.md), sections 2 and 8). In the first kind, a single honest approval is enough to sign, and one approval can produce several signatures on its message.
- The sealed form tolerates no cloned signer at $`T=f+1`$ with $`f`$ cheaters, and a false tag does not identify its sender. Each set of signers that any process has ever admitted needs one signer that is never cloned and whose store is never read later. Such a read opens the recorded pads and seals of the clones, and [at most f reads then expose the key](../../proofs/resets-lift-seeds.md#8-a-later-fall-and-links). Key generation also needs one such holder. In two cases the sealed form is weaker than the plain one: when all signers restart on the same bytes for salts or run twice from a snapshot taken after the salt (in that case two signatures reveal the key: [attack](../experiments/attacks-frazil/tests/serac_more.rs); [specification, section 10](../../specs/serac.md)), and when a share is read later, which rebuilds past noise. The sealed form admits no dealer: `deal` and `take` refuse a sealed profile, and `Keygen::sealed` refuses the keys of a dealer. After $`2^{32}-1`$ salts a Party joins nothing, and a new Party holds no item. The form has seals and no fresh places. An approval given to any process counts for its party, and a withdrawal does not reach a clone.
- Under static corruption, streams from AES add [one term per hidden key and a factor below 1 + 2<sup>−27</sup>](../../proofs/serac-streams.md) over $`2^{64}`$ batches, including failed ones, and $`2^{65}`$ releases under all keys. Under adaptive corruption the keys under all seeds count. On plain AES, $`f`$ cheaters can search for one key among those of all batches, and the key of the stream `source` in a batch of 36 nonces reveals the signing key. [The factor](../../proofs/serac-streams.md#1-the-theorem) is $`e^{\sigma}`$: the largest batch adds less than $`2^{-91.7}`$ to $`\sigma`$ (a batch of 1,024 kits less than $`2^{-96}`$), a run of key generation less than $`2^{-100}`$ and a release less than $`2^{-106}`$. For an ideal cipher, static corruption and these counts, the largest term that reads no call is the far end of the test, slightly above $`2^{-99}`$ at [the sizes of the proof](../../proofs/serac-keys.md#3-the-joined-bound) per run of key generation or deal, failed ones included. `Party::batches` counts the batches of all kinds that a holder joins, in memory only, and no call stops at this count. The coordinator of one key can exhaust a low $`B`$ with batches that it causes to fail, after which the holder joins no batch under any of its keys. An honest key alongside the key of a corrupt dealer on the same set-up is covered only outside the sealed form, by [a further proof](../../proofs/second-committees-seeds.md#3-serac), which [the file on streams](../../proofs/serac-streams.md#7-other-games-and-forms) extends to streams from AES, plain or whitened, with an ideal cipher under adaptive corruption. Both depend on obligations that no call checks.
- Batches of nonces and kits do not check values modulo $`P`$, so all honest code must compute them identically. A writer of the store who changes one point of $`\Gamma`$ and recomputes the digest can make the keys open on a false number ([attack](../experiments/attacks-frazil/tests/serac_more.rs); [specification, section 2](../../specs/serac.md)).
- The crate has no repair, refresh or transfer of the key, so one lost share or one lost store of Keys ends the key. [A transfer of the key](../../proofs/serac-key-move.md#2-the-theorems) to a new committee on a chain is proved on paper for the second kind among $`3f+1`$ holders, on Keccak streams, for classical queries and for corruption fixed before a party draws its keys for a committee. It changes set-ups, profiles and deals, so it does not cover the keys that this crate makes. One cheater can make any run of key generation fail, even after seeing $`\rho`$ or $`\mathbf{t}`$, and some holders may pass while others do not. A holder that has passed keeps its share until its operator retires it.
- All holders answer each round of each batch, and all signers each round of signing. An abort does not identify a cheater, and a refused test looks the same as a lie.
- A party runs one batch at a time, so a first signature waits for all three kinds in sequence. A party holds at most 8,192 items and attempts, and a restart loses them all. The coordinator asks for no batch that can pass this bound by its own count, which leaves out the items of other sets of signers. A caller that fills the bound and has no ready attempt left has no room for one until `discard`.
- A holder expands one seed per set of $`f`$ others in each batch and in each release of the second kind (735,471 at 17 of 25).
- The bias of a response in the direction of $`c\mathbf{s}_1`$ is too small to observe in signing, so it is measured on real nonces and kits that meet many challenges in the clear. A second test shows that a release opens if and only if the kit passes.
- A new version refuses all stored shares. A new version of the engine also refuses stored set-ups.
- Running time shows which strings a sampler refused and which public test refused an attempt. Wiping is a best effort, and a panic skips part of it. Messages withheld because of a refusal remain in freed memory under their pads.

## See also

[Measured rows](../../benchmarks/designs/serac.md), [translation](../../lean/ties/Rust/Serac).
