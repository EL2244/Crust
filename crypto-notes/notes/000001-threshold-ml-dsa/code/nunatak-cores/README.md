# nunatak-cores

## Overview

This crate is an implementation of Nunatak on cores, to the specification in [specs/nunatak-cores.md](../../specs/nunatak-cores.md). Its signatures, made by f + 1 signers, are standard ML-DSA-65 signatures that an unmodified FIPS 204 verifier accepts.

The bulk of the work precedes the arrival of the message. The signers, joined by f helpers taken from the key holders, form 2f + 1 *preparers*, and these run batches on [the seed engine](../seed-engine/README.md). During a batch the preparers round shared *nonces* as well as shared preprocessed digit values. The design takes its name from these digit values, the *cores*: uniform vectors that keep the low part of the commitment hidden. Every core is split into *blocks*, and once the message has arrived the signers open the blocks one by one.

The code uses some further terms:

- *Items* are nonces and blocks. Using one nonce with one challenge is an *attempt*. Items that no attempt has opened sit in the *pool*, available to a later attempt.
- A signer uses a *tag* to check the opened sums before releasing its mask.
- *Void* attempts are those that a signer strikes in its batch.
- Each key is identified by a *kid*.
- The seeds of a set-up are expanded through *long streams*.

In addition to the plain schedule, the crate offers two others:

- In the *slots* schedule, all 3f + 1 holders prepare, and one message conveys f + 1 gates ([proof](../../proofs/seed-engine-packed.md)).
- In the *turns* schedule, additional holders, the *approvers*, send the signers a MAC on every message, so that sets of signers can alternate ([proof](../../proofs/cores-joined.md#5-two-schedules)).

The crate comes in two forms, whose proofs differ in whether they program the hash. The exact form's proof does not ([page](../../ideas/test-opened/nunatak-plain-cores.md), [proof](../../proofs/nunatak-plain-cores.md)), and the coarse form's proof does ([page](../../ideas/test-opened/nunatak-cores.md), [proof](../../proofs/nunatak-cores.md)). Both are built on [the proof for cores](../../proofs/cores.md), [the engine's proof](../../proofs/seed-engine.md) and [their join](../../proofs/cores-joined.md). A *sealed form*, enabled by a feature, copes with cloned or reset processes ([terms](../../specs/seed-engine.md#12-the-sealed-form)).

## Security assumptions

The adversary corrupts at most f holders, all of them statically, from the start. The coordinator may lie.

The exact form depends on the standard signer's unforgeability when t is given, together with a premise about ExpandA. The coarse form assumes security against key-only forgery, in a model where the hash and ExpandA are random oracles. In both forms the masks account for a loss of 3Q MLWE terms over Q attempts.

In the machinery, KMACXOF256 plays the role of a PRF and cSHAKE256 that of a random oracle. Pairwise keys come from ML-KEM-1024, and long streams run on AES-256 if the set-up selects it.

## Obligations of the caller

The caller

- builds each Approval itself, from a message that it approves and from the group of the share whose own report names the key, profile, holders and origins that its approval is for ([section 7 of the engine](../../specs/seed-engine.md#7-set-up)). A group obtained from another party may be the group of another list. It passes the Approval to every call of Party::sign and Party::approve, and when acting as a signer it calls Party::withdraw on revoking the Approval;
- gives fresh uniform bytes to salt, join, key generation and import, never uses a set of bytes for more than one call, and erases the bytes once their call is done. As an owner it puts its stored count of splits in eight of the 64 bytes for import::split, which no call checks (section 6 of the specification). With plain keys a given Party refuses the bytes of its most recent salt, whereas Keygen::new, a new Party and a restart test nothing. That is why, after Used, the caller mends its source before it builds anything anew;
- limits the attempts that it joins under one key, keeping the number of attempts under the key, summed over all holders and splits, below 2^64:
  - Party::joined keeps an in-memory count of the attempts of one Party since Party::new, and no call refuses once the cap is reached. It falls to the caller to keep [a single stored total](../../proofs/nunatak-cores-as-specified.md#4-counts) summed over every Party built on the share and over all splits of the key, outside each disk and memory that may be restored or cloned, to raise it by the attempts of a request, in a whole write, before submitting that request, and to submit no request that exceeds the cap or while the total fails to read;
  - with no holder seeing all batches, section 7 of the specification tells each holder to stop at 2^64 (f + 1)/(N - f) joined attempts and to accept no count from a peer;
  - the bound is necessary because the coordinator starts batches and picks any admitted signers and preparers without an approval;
- never clones or resets a Party or a Keygen, because a clone that runs twice reveals the key. It may keep a Share and Keys and construct a new Party, and such a Party holds no items;
- stores the Share together with its group, and Keys, only authenticated under a separately held key and only in storage that nobody else can write. Even a store protected by a MAC can be read through blind writes combined with loads. Beyond that, the caller:
  - treats Keys with the same secrecy as a Share;
  - erases Keys at the same time as the last Share that has admitted them. An owner's instruction to erase a share does not remove them, and they persist until the operator retires them;
  - regards Keys as shares of every key that has ever run on them, given that no migration is specified for a shared set-up;
- calls Keygen::new, Maker::start and import::take only on a set-up that it has chosen itself. Along with this, the caller:
  - gives these calls, from the record it keeps itself, its dealer's public key (none for a run) and the holders' ML-KEM keys, from which they derive the origin and the digest;
  - receives the string over a private link that authenticates every byte, because the string's digest is unkeyed;
  - names no dealer that the key does not trust, since together with the coordinator a dealer can read the key from one signing;
  - never designates a holder as dealer when it relies on [the adaptive proof](../../proofs/cores-adaptive.md);
- provides the profile, the holders and their authentic ML-KEM keys, which have no other use, from what it knows itself, and limits how many key-generation runs take place. It obtains the public key from its own share after all holders have reported, over authenticated links, the same kid, tr, profile, digest of the holders and both origins. It verifies these against its own record and makes sure that every one of the N reports names this group's kid and tr;
- as an owner, waits to start until all holders have reported the set-up with its origin, which it checks against its own record. To import::split it passes:
  - the terms from these reports and never from its profile, after first checking that all N reports hold identical terms naming its version of the engine (no call makes this check);
  - the holders' ML-KEM keys, as they appear in its own record;
- in handling shares:
  - erases a share on its owner's instruction only for the kid named in that instruction;
  - accepts no string for a public key whose share it has already stored;
  - replies to Used with a report only if import::holds passes both on the stored share under this kid and on the keys and string that take received;
  - does not send Share::report before the share is stored;
  - keeps one record for each public key;
  - organises shares, approvals and counts by kid, and for a key's bounds sums the counts over all of its splits and over failed runs;
  - never erases or overwrites a stored share on its own or on another word than the owner's (or that of all operators, once the key is retired);
  - gives up on a key generation that times out;
- ties each ML-DSA key to one profile (form, slots, approvers, and plain or sealed). Further, the caller:
  - if it relies on a bound for one form of long streams, joins and admits set-ups of this form only, and on taking the key tests the byte of the form in fresh reports on its set-up, one from each holder (section 7 of the specification);
  - for the coarse form, imports no key that has ever signed;
  - accepts a dealt share once, under the digest of the authentic key at the far end of its link and the public key that it knows to be this owner's. import::take is given the names of all stored keys, and of erased keys for as long as their Keys are kept;
  - when it is the owner, names only the one set-up that all holders have reported on its links;
  - under an imported kid, stores a trial from the owner's link before it joins any batch or run or approves anything;
  - meets the duties of an import set out at the end of section 6 of the specification and in [Tables 5a and 5b](../../proofs/second-committees-seeds.md#5-yedoma);
- as an owner, in an import:
  - sends a single time on each link, after making a durable record of the send;
  - uses import::matched to check the digest that accompanies each report. The holder computes this digest by import::handed from its stored share and sends it only to the owner, over the private link;
  - maintains one digest that covers everything it stores for a split, verifies it on every read, and counts a failure of this check, or of import::matched on a report that names the latest split, as a refusal;
  - stores the secret key and the key of its links in the forms that import::keep and import::keep_link return once. These calls test nothing. In the same act the owner checks the stored form of the secret key by import::test_copy on the tr of a public key obtained independently of this read. On failure it changes nothing, and only after the check has passed does it replace each copy without a digest, backups included. If an interruption comes between writes, a copy that passes replaces the others, and no load or restart repeats this act. The owner reads the key of its links by import::read_link, passes to import::split the secret key as read from its store, and checks that key by import::test_copy on the tr of its record, before it marks a kid as dead and before every instruction to erase;
  - marks a kid as dead in its records before its instruction to erase is sent;
  - never erases the key in response to reports under a dead kid;
  - writes its record and copies in one piece, enters the name of each copy into the record, does not replace the other places of the key, and of each secret that the last erasure takes, but erases them before the first split, and performs the last erasure in the three steps that section 6 gives;
- as a holder, builds its statement on a release out of the values that Party::sign_and_tell returned under this kid, as kept in memory, and never out of a signature or another party's statement (sign reports nothing);
- calls Party::abandon and Coordinator::fail if a batch times out or a preparer does not pass, which it learns from all preparers before the next Coordinator::ask. If signers' answers fail to arrive it calls Coordinator::begin or resume, and if the parties and the coordinator stop agreeing on what is held it calls Party::discard and Coordinator::discard.

When the feature sealed is enabled, a profile can select the sealed form (section 9 of the specification, [proof](../../proofs/resets-seeds.md)). This form tolerates clones and repeated or known bytes if key generation has one holder, and each batch one signer, that is honest and never cloned, and whose store is never read. A caller that uses this form

- discharges [the engine's duties for this form](../seed-engine/README.md);
- creates one engine Process at every start and reads all Keys through that Process;
- uses keygen::sealed::Maker to generate keys;
- names the sets of signers through Party::admit_sets at every preparer;
- adds up counts across all values, starts and clones;
- passes Maker::finish and import::take the names of all keys that it holds or has held, from a list that survives a disk being restored.

Restores also roll back the stored totals of attempts and of key-generation runs, so the caller keeps these totals outside each disk and memory that may be restored or cloned. Under a sealed profile the crate accepts imported keys and dealt set-ups too, and [a further theorem](../../proofs/nunatak-cores-imports.md#5-bad-draws-state-reset-and-cloning) covers them on one list if a dealer goes unread, as does an owner until its last erasure, if their 64 bytes stay secret, and if the caller follows five rules on links (the rest is in section 9 of the specification). Repeated bytes are permitted only for sealed keys, and even for those only inside one process. To restart on repeated bytes is in effect to clone each name. This is why a clock, or a counter that no restore rolls back, should go into the 64 bytes of salt and start. Under a sealed profile neither join nor take reads its bytes.

## Building and running

    cargo run --release -p nunatak-cores --example demo
    cargo test -p nunatak-cores
    cargo test -p nunatak-cores --features lab
    cargo bench -p nunatak-cores --bench rows -- quick
    cargo bench -p nunatak-cores --bench rows -- quick guards=yes
    CT_EXAMPLE=sealed bash ct.sh nunatak-cores
    bash check.sh reference cores-carries cores-attempts

The features instruction and sealed are on by default. check.sh also tests the crate with sealed turned off, and built that way the crate refuses sealed keys. Besides sealed, the features are:

- instruction, for the processor's carry-less multiplication;
- parts, which makes circuits and layouts visible to other signers and which the refinement proof reads too;
- lab, with support for the tests: omitted rules, hooks for cheaters, and a trusted party standing in for batches;
- whitened, which turns on the engine's [whitened streams](../../specs/seed-engine.md#13-whitened-streams) so that a test can check that this crate refuses them.

The last command compares constants in the tests with the values of the scripts in [calc](../calc). In the demo, the benchmark and ct.sh, lab is off. check.sh runs vectors and the campaigns on batches and key generation with lab and also without it.

The benchmark times the steady state and has separate rows for:

- the batch that fills the pool;
- a first signature from batches of four attempts (the setting batch = 4);
- the pool held in memory (store-pool, all pools in turns), which the row store does not include.

The cells 3-of-7, 4-of-10, 5-of-13 and 9-of-25 (run only when named) are on slots. turns=yes (or approve=A with A = 2T - 1) lets 2T - 1 holders approve. The demo runs both schedules at 3 of 7.

## Correspondence with the specification

| Step of the specification | Code |
|-|-|
| Profiles, roles, chains, ranges (section 1) | profile |
| Keys, key generation, import (sections 2 and 6) | key, keygen::{Keygen, Host}, import |
| A batch (section 3) | items::Order, circuit, layout, values, batch::{Batch, Watch} |
| Signing (section 4) | Party::{sign, sign_and_tell}, sign, view, Coordinator::{begin, round, resume} |
| Slots and turns (section 8) | Profile::{packed, approved_by, runs}, layout::Slot, Party::approve, Coordinator::approved |
| The sealed form (section 9) | Profile::with_seals, keygen::sealed, Party::admit_sets, and the lines under the feature sealed |
| Rules on items (section 5) | pool, Party::{salt, join, step, verdict, abandon}, Coordinator::{ask, request, batch, fail} |

## Verification

[Theorems in Lean](../../lean/ties/Refine/NunatakCores) show that the translated code computes a Lean form of the specification and does not panic on incoming bytes.

For the plain form and the sealed form alike, they cover:

- profiles and stored keys;
- import, with the owner checking its copy and the holder checking a string that arrives again;
- views, checks and the messages exchanged in signing;
- the pool and key generation;
- batches on the engine's statements;
- all the public calls of Party, Maker and Coordinator.

For each run of a holder, they also establish three properties:

- a step is sent in order, at most once, on one message and after its checks;
- no item name is opened twice;
- Party::sign_and_tell acts like sign, and for each release in its reply the one value it reports is the commitment hash that its view keeps.

No theorem relates the hash reported by Party::sign_and_tell to the message. For gates that compute sums and products of bits, the circuits are proved to add. The gates that lay out a batch do so on each record in the clear that is true of their program; no theorem shows that the shared values of a run form such a record. Engines that add along the chain of a row of the specification give, row by row, [a profile of the games in Lean](../../lean/ties/Refine/NunatakCores/Modelled.lean) together with the ranges the code tests. These engines are written out in both forms for nine of 17. The theorems claim nothing about a security game, about correct values coming out of a batch, or about an honest run ending in a signature. They also make no statement on what a seal hides, or on what a clone of a holder can do.

The theorems assume:

- 64-bit words;
- keys on all sets;
- caps on lists and counts (2^29 entries in a pool);
- calls on AES-256 that compute a fixed function, and an alignment call that returns;
- streams that hold enough good strings. Where a stream lacks enough values in range, the theorems are not false but [say nothing](../../lean/BOUNDS.md#s33) ([the same goes for batch draws](../../lean/BOUNDS.md#s51)). Among their hypotheses is that [a good string follows](../../lean/BOUNDS.md#s49), and they read pads and weights from the [first 2^56 bytes](../../lean/BOUNDS.md#s48) of a stream and from nothing later ([the engine has the same limit](../../lean/BOUNDS.md#s57)). The challenge sampler reads [at most 256 bytes](../../lean/BOUNDS.md#s4), and past them model and crate close the attempt;
- in key generation, no keys of another holder with the digest of the keys on which a holder started;
- for the claims about runs of a holder, batches whose final digests all differ. A pass refuses any digest still named in memory or in its request, and the coordinator can get names dropped.

In either form, this last premise fails if the input of a salt repeats, or if a Party is cloned or reset.

The theorems are stated for the build with parts and sealed, with carry-less multiplication done in software. The feature instruction, which is on by default, uses the processor's. None of the theorems addresses builds without sealed, the features lab and whitened, the engine's firm plans, Keccak on eight lanes, timing, erasure, or whether allocation succeeds. That whitened streams are refused is checked by a test, but by no theorem.

The compiler, the translators and the models of Rust's standard library are taken on trust. Each change marked kill in mutants.tsv, mutants-copy.tsv, mutants-handed.tsv, mutants-holds.tsv and mutants-release.tsv makes a proof fail, and the harmless changes produce the same translation.

### Tests

Every refusal test has a passing counterpart.

- On real batches: signing under three standard verifiers, batches compared with the values in the clear, cheating dealers and signers, key generation, approvals, recovery after false messages, and vectors. With slots, the cheaters lie in both forms, each in all four slots at 4 of 10.
- On the trusted party of lab in place of batches:
  - releases of the exact form compared with FIPS 204's loop on the same nonce, with cheaters at the ends of their ranges;
  - pass rates;
  - most refusals in signing;
  - the campaign of altered messages on signing;
  - attacks that succeed when rules are omitted.

  Five rules on items (those on parts, sets, locks, failed batches and voids) have a refusal test but no attack, because the known attacks are also stopped by erased items.
- In the sealed form: signing on generated and imported keys, refusals, vectors, and campaigns on batches and key generation.
  - ct.sh on the example sealed finds no branch, index or division on a secret.
  - The tests replay clones or repeats on dealt Keys, pairing each with a counterpart. Some of these replays solve for s_1 and s_2 on cores of one block:
    - bytes that recur after another draw, within the process of each signer, reveal s_1 and s_2 in the plain form and are refused in the sealed form;
    - clones of all signers that replay a batch unchanged reveal them in both forms;
    - alongside one signer that is never cloned, this replay fails in both forms, also with f cheating helpers.
  - No test here replays clones of a preparer that fork a batch of the plain form. Those clones [reveal the key nonetheless](../../security/randomness-seeds.md#nunatak-on-cores).
  - The remaining replays test what gets opened.
- Campaigns of altered messages stop after 20 seconds, so a default run reaches a sample of its cases, on batches a small one. The full campaigns (HOSTILE_SECONDS=0), run with lab except for those on plain key generation, find no fault.
- On x86-64 and x86-64-v3, `bash ct.sh nunatak-cores`, which runs [examples/ct.rs](examples/ct.rs), finds no branch, index or division on a secret. With [the Valgrind of common/ct](../common/ct/README.md) it finds no secret byte in dead stack frames, because the driver draws its bytes before each step and erases them. The run covers:
  - both forms, on one slot and on slots;
  - approvals;
  - the joint mask m_0 and the release modulo q (4 of 10);
  - points in GF(4), GF(16) and, on dealt keys, GF(256).

## Limitations

- Every part of t is public. In the exact form, the margin covers 2^64 attempts of one key generation with no bit to spare; in quantum gates it is about 3 bits short ([estimates](../../proofs/nunatak-plain-cores.md#4-the-theorem)). A cap at each holder keeps attempts within this count only for splits on the same holders. Each further list of holders can add 2^64 attempts. Streams from AES add a term per key of a hidden stream and, for repeated blocks, [a factor close to 1](../../proofs/nunatak-cores-lifts.md#4-streams-from-a-cipher) against classical queries, while callers keep their caps on joined attempts. For quantum queries, repeated blocks cost [a term](../../proofs/seed-engine.md#9-what-it-costs) of up to 2^-90 per batch of 32 attempts, and four times as much at 64. Over 2^64 signatures the term for keys [voids the bound](../../proofs/nunatak-cores-lifts.md#6-what-the-rules-are-for-and-limits) at 2^128 queries in 2^64 layers. Hence plain AES, the only form on the cipher that the crate admits, has no quantum bound at depth 2^64.
- Any f + 1 stores suffice to recover the key, and old nonces can be reconstructed from long-term seeds.
- Erasure is best effort. The tests search freed heap blocks and, after most passing calls of a holder and of an owner, the stack, but a panic skips part of the erasure. Timing reveals refused draws and public verdicts, a class of leak described for several crates in [the code's README](../README.md).
- The sealed form adds no round. Limitations specific to it:
  - Signers send more bytes. [A count of seals and tags](../calc/security/resets-seeds-costs-cores.py) for the coarse form on three stages and batches of 32 finds that a signer sends 0.11 to 0.46 kB more with each signature than in the plain form from 3 of 5 to 9 of 17, and 1.1 to 4.6 kB more on slots from 3 of 7 to 9 of 25. The difference is greater on slots because the sealed form has no fresh places and has seals do their work.
  - With f cheaters among the signers, a single clone reveals the key even in the sealed form.
  - Since the coordinator picks among the admitted sets of signers, every set ever admitted by any process must contain a good signer, whose store is [never read later](../../proofs/resets-lift-seeds.md#8-a-later-fall-and-links).
  - In three cases the sealed form is weaker than the plain one: when all signers restart on the same 64 bytes or run twice from a snapshot taken after the salt, in which case two signatures of the coarse form reveal the key; when a share is read later, which exposes past masks; and after 2^32 - 1 salts of one value, which requires a new load that drops all items.
  - An approval counts for its party whichever process receives it, and withdrawing it does not reach a clone.
- A fault of the machine or an unequal build at an honest party [counts as its corruption](../../security/randomness-faults.md).
- An abort does not identify any party. One altered byte fails a batch along with every item it names. A refusal in signing closes all of a signer's started attempts. A false tag drops all items of a signer, those of other signer sets included. An approval names no signer set.
- A pool handles a single set of signers and preparers. Every round of a batch needs an answer from all preparers, and every round of signing an answer from all signers.
- With slots, all 3f + 1 holders answer in each round of a batch. Turns need one pool and one Coordinator per set of signers. An answer of Party::approve is irrevocable and holds for all attempts of the batch it names. The coordinator chooses the approvers, and the proof guarantees T' - f honest approvals among the T' signers and approvers. Because the trusted party of lab handles only one slot, tests on slots run on real batches.
- A party runs one batch at a time and joins no batch that could take it past 8,192 items and attempts. A coordinator enforces this bound only within its pool, so with turns it is up to the caller to choose batches whose pools together stay within it.
- A holder stores one seed per set of f other holders (12,870 at 9 of 17) and expands all of them in each batch. Profiles exist only for f = 1, 2, 3, 4, 6 and 8, and on slots for f = 2, 3, 4 and 8. At f = 8 on slots, a holder among 25 stores 735,471 seeds (23.5 MB) and up to 6,380 keys for covers, the masks derived from MACs.
- Signatures are standard, yet some standard signatures are never output, because the tests use narrower ranges than FIPS 204's. A signer can stop once it has seen a response, and one approval can produce several signatures on its message.
- For imported keys, the join has a proof if the key and nonces are sampled. [A further proof](../../proofs/nunatak-cores-imports.md) adds keys derived from the standard's seeds, adaptive corruption and, with streams from Keccak, quantum queries. It holds on ideal links, for an owner left unread until it has erased the key. It assumes the duties of section 6 of the specification, among them these, which no call checks:
  - one form of long streams for all splits of a key;
  - the count of splits in the 64 bytes;
  - a new erasure of strings and digest before each instruction or split;
  - the seeds of the key and of the key of its links in the last erasure, with whole writes at owner and holders and [four rules for a disk that tears](../../proofs/yedoma-imports.md#6-erasure-never-loses-the-key);
  - the check at an instruction to retire;
  - in the sealed form or where bytes may be known, its rule on keys, coins, labels and signatures of links.
- The crate has no repair of shares and no refresh ([a refresh among the same holders](../../proofs/nunatak-cores-refresh.md) is proved on paper). It refuses whitened streams.
- A new version refuses stored shares, and nothing migrates a key to it. As a result, a key ends when too few of its holders remain on the old version to prepare and approve, which at N = 2f + 1 and on slots happens at the first change. A new version of the engine also refuses stored set-ups.

**See also.** [Rows of nunatak-cores](../../benchmarks/designs/nunatak-cores.md), [translation](../../lean/ties/Rust/NunatakCores).
