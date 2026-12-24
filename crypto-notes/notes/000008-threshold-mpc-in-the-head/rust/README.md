# Threshold MQOM in Rust

This folder's implementation of MQOM 3.0 at level 1 for `gf16-fast-ct` and `gf16-short-ct`, the sets over GF(16) with correlated trees, comprises the single signer, key generation and presigning in an actively secure MPC, and the two signing rounds. Its signatures pass the reference verifier. [Proofs](../lean/ties/README.md) cover the single signer, the two rounds, the coordinator and some maps on shares; [tests](#tests) cover the rest. [Taint tracking](../bench/ct/README.md) on the machine code finds no branch or address that depends on a secret, apart from the outcomes of checks and the last challenge.

The protocol is given in [the paper](../paper.pdf) and its terms in [SOUNDNESS.md](../SOUNDNESS.md#terms). The MPC, the channels and the benchmark driver come from the [threshold FAEST code of note 000006](../../000006-faest/potluck/rust/), which must sit beside this note. The code needs Linux, the Rust release named in `rust-toolchain.toml` and an x86-64 processor with AES-NI, PCLMULQDQ and AVX2 ([REQUIREMENTS.md](../REQUIREMENTS.md)). Third-party crates appear only in `fuzz/`.

- `crates/mqom` is the single signer, written from the specification and split into a part before the message (`presign`) and a part after it. Each tree is stored as one sum for each level (the compact table). `sign` draws its own coins. `presign` and `sign_with` take them from the caller, who must draw them uniformly and afresh for every call and keep all but the salt secret. A caller of `presign` must also keep the table and the hidden value (the input to the last hash that round 1 opens) secret, and complete each presignature once.
- `crates/mqom-threshold` has key generation, presigning and the two rounds. All holders of the key take part in presigning. A run produces a batch of presignatures whose signers are the `t` or more holders the batch is made for. The MPC can open some wires of the S-boxes under masks (*masked wires*), which saves rounds and costs traffic; a *setting* determines this trade-off.
- `crates/mqom-cli` has `tmqom`, a program that runs one party over encrypted TCP. Called without arguments, it prints its usage.

| Command | What it does |
| --- | --- |
| `sh scripts/demo.sh` | A 2-of-3 key, a presignature and a signature, with three processes |
| `cargo test --release` | The tests (2 min) |
| `cargo test --release mask_tests -- --ignored` | The masked wires at full size: both sets at the default setting, and the fast set with fewer rounds (4 min, 5 GB) |
| `sh scripts/reference.sh TREE` | Threshold signatures under the [reference verifier](../vectors/README.md), whose source tree is `TREE` |
| `sh scripts/differential.sh TREE` | The single signer against the reference code, in builds for AVX2 and for this processor (10 min on 8 cores) |
| `ONLY=sanitize/address ../check.sh full` | The tests under AddressSanitizer, with overflow checks (9 min) |
| `fuzz/run.sh [SECONDS]` | [Fuzzing](fuzz/README.md) of the verifier, the parsers and the protocols (5 min by default); that page also has the commands for planted faults and for Miri |
| `sh scripts/float.sh` | Floating point in `tmqom` is confined to the functions of `tools/float.txt`, which see times and sizes only |
| `ONLY=mutants/rust ../check.sh mutants` | The tests on changed copies of the code (about 35 core-hours; needs cargo-mutants 27.1.0) |
| `sh scripts/reproduce.sh` | The measurements in [`results/`](results/) and the paper's table of them (25 min) |

## Single use

Completing a presignature for two messages reveals the key. A batch is made under one of the paper's three rules, listed below in the paper's order, and presigning begins only after the parties have confirmed that they hold the same rule. Each signer stores the rule with its seed, the short secret from which it derives its pads and MAC key for the presignature, and round 1 uses this stored copy whatever the configuration says later. `tmqom` reads the rule from the line `reuse-rule` of its configuration and has no default.

| Rule | Who can sign | What it relies on |
| --- | --- | --- |
| `external` | Any `t` signers | A log, supplied by the deployment and shared by all signers, that assigns each presignature to one message for good and that whoever relays the messages (the coordinator) and `t - 1` corrupt parties cannot alter. The code does not read it: before round 1, each operator must take the message from the entry for the presignature, once that entry is final |
| `allot` | One quorum of `t` signers, derived from the session name (`sid`) of the presignature | The signers' stores |
| `overlap` | Any quorum with at least `(m + t) / 2` of the `m` signers | The signers' stores |

Whatever the rule, a signer binds the presignature on disk to the digest of the first message it answers, before it sends anything. A crash can cost a presignature but does not free it, provided that the storage keeps every write it has reported as flushed. Restoring a store from a copy does free it, so stores must be kept out of backups and snapshots. If a host has to be restored, every party runs `tmqom discard --presignature all` before anyone signs again. A presignature is usable only with the source code that made it, and `tmqom` erases any presignature that another version made.

The code does not restrict key generation to a single attempt; the security bounds lose a factor equal to the number of attempts. The [deployment requirements](../../000006-faest/potluck/rust/README.md#deployment-requirements) of note 000006 apply here too, with `tmqom` for `tfaest` and without those on resharing.

Any program using the library directly must provide three things that the library cannot test:

- an actively secure MPC, new for each run;
- for key generation and presigning, channels named by the ordered list of the members fixed with the key;
- a `Store` that protects its records like key shares and whose calls are atomic, durable and never undone (the store on disk is part of `tmqom`).

A call of `round1` or `sign` is the approval of its presignature, quorum and message, and none of these may be taken from the public part of a presignature.

## How the code instantiates the paper

- Both the PRFs and the digests use SHAKE256, with a domain name and length-prefixed fields. Seeds are 256 bits long, and pair keys, which each two holders share, are the same length. At any point where the paper takes `pk` as an input, the code uses a digest of the name of the set and `pk` in its place. The digest of a message covers that value and the hash that MQOM itself applies to the message, `Hash_3(msg)`.
- A `sid` results from hashing a digest that names the key and its sharing, the signers, the rule, the settings, a checksum of the sources, the list of members, a fresh nonce from each party, and the index of the presignature in its batch. In its record, a signer keeps the set of signers alongside its seed, the rule and two states of SHAKE that have absorbed its part of the public values, all under a checksum. The masks of round 1 hash this set after the `sid`, since the paper's `sid` names the signers.
- The MPC is run by a committee made up of all the holders and no other parties. `tmqom` binds the list of their names to the key; the operators are responsible for ensuring that each channel key belongs to the party with that name. Each pair key is the sum of two parts that its two holders exchange during key generation.
- The parties compare a digest of the commitments before they open the public answers to the first challenge, and a digest of the stored states before they open the padded shares (each signer's shares under its one-time pad).
- The sharings are chosen so that the first `t - 1` padded shares are zero (change (d) of Proposition 4), and these are left out of storage. The coordinator stores the leaf commitments of each tree as one sum, and an opening recovers the missing commitment from that sum.
- `tmqom` has the members of the quorum exchange their messages directly. Each member erases its seed once it holds the signature. The library also provides each of the two rounds on its own, for use with a coordinator.
- `split` takes an existing key and shares it on one machine; a key is shared only once, and that machine and whoever keeps the key afterwards must stay uncorrupted. Each share goes to its holder over a private authenticated channel. A key that is kept serves only to sign in one step with fresh coins, under the same parameter set.

## Tests

The single signer, both rounds, the coordinator's interpolation and some maps on shares are [proved](../lean/ties/README.md) equal to their models, as translated by Aeneas, for given coins and over models of note 000006's core crate. The tests below cover these as well, and the rest of the code.

### Protocol

Presigning is tested with note 000006's three-party MPC in a 2-of-3 group and with its Shamir-based MPC in a 3-of-5 group.

- **Honest runs.** The single signer passes the known-answer tests. With the MPC's programs run in the clear, a threshold key and signature match exactly what the single signer outputs on the same coins.
- **Openings.** On the fast set without masked wires, the openings of key generation and presigning are compared with the list and order that the paper gives. The padded shares and the messages of both rounds are rebuilt from the seeds, and the tests confirm that no opened value equals a secret. Every masked wire has to be hidden by its own coin, in a valid order; a mask-tracing test from note 000006 confirms this for small trees and, in the slow tests, for full-size trees, under the default setting of both sets and the fast set's setting with fewer rounds.
- **Coins.** Pads and masks are sensitive to every byte of their inputs. Seeds, nonces and pair keys come entirely from the operating system.
- **Cheating.** False results of round 1, shifted answers, shifted key shares, damaged records and parties at odds over the terms of a session all end in rejection. In both groups, under `allot` and `overlap`, no selection of `t - 1` corrupt signers and two quorums completes two messages. On the fast set, sampled deviations in the messages of corrupt parties end in an abort or in valid outputs on which the honest parties agree.
- **The store.** It returns only after flushing all changes. Its bindings survive restarts, torn writes and failed flushes, and it erases the records of other versions.
- **Formats and counts.** Further tests fix the limits and encodings of keys, records and files, the search for the least counter, the number of S-boxes and the stages in the cost reports.

`examples/replay_signing.rs` in `mqom-threshold` prints what each party puts into the MPC, gets from it, sends alongside it, is asked and answers. The protocol in Lean [sends the same bytes](../lean/README.md#comparison-with-the-rust-code) on these transcripts.

### Comparison with the reference code

`scripts/differential.sh` compares the single signer with the reference code, built as a library whose coins the caller supplies. It runs every set through all 100 known answers and 2,048 keys with random and extreme coins, on messages from 0 through 511 bytes and on some as large as a megabyte. Keys and signatures match byte for byte. The two verifiers give the same verdict on signatures with a changed field or length, and on signatures from a signer that breaks one rule and keeps its hashes consistent (`tests/support/signer.rs`): a wrong solution, answer, masked value, node or leaf commitment, a counter with too few zero bits, a later counter. Both accept those that are valid because the challenge happens to cover the error or the signer grinds until it does. The AVX2 and AVX-512 builds print the same table (`results/differential.md`), and the comparison finds five faults that the script plants.

### Fuzzing and sanitizers

[fuzz/](fuzz/README.md) holds eight targets modelled on those of [note 000006](../../000006-faest/potluck/rust/docs/testing.md#fuzzing-and-miri): edited signatures, a signer that breaks one rule, key shares, the store, configuration files, the messages of the two rounds, and key generation and presigning with corrupt parties. The first two compare their verdicts with the reference code. In builds for AVX2 and AVX-512, 16.5 million runs of the first six targets and 8,346 of the last two end without a failure, and in the AVX-512 build the fuzzer finds, as it must, all 17 faults in `fuzz/planted.txt` (`results/fuzz.md`). Since these crates have no unsafe code outside tests but what the macro `spare!` of note 000006 expands, Miri is used to check their calls into the crates of note 000006; four short tests pass in both builds (`results/miri.txt`). Under AddressSanitizer, 89 tests pass ([record](../results/check-full.txt)).

### Changes of the code

The [mutator](../../../tools/mutate/README.md) applies 4,118 small changes to operators, constants, conditions, statements, wipes, guards and hash inputs in the three crates, one at a time. Among them, 146 are [hand-written](../mutants.toml) and, for example, shorten a mask, a pad or a comparison, fix a coin or swap two steps. Of the 4,118 changes, 295 fail to compile and the tests detect 3,677, in 32 cases because they do not end. The other 146 change no result on inputs that a caller can produce, repeat a check or a wipe, or affect only time, memory or a report; [each comes with a reason](../mutants-survivors.txt). The records are in [`results/`](../results/).

### Timing and leftover secrets

[bench/ct](../bench/ct/README.md) tracks taint through the machine code, times it on nine processors and searches for what calls leave behind. It does not cover the files and channels of `tmqom`. The timings use the Cargo profile `measure` and the allocator of `tmqom`, which comes from note 000006 and wipes memory when it is freed. Programs that use the library should take them too. Without this allocator the single signer and the MPC leave secrets in freed memory.

Key generation, splitting, presigning, signing, the rounds and the encoding of shares execute within the [guard](../../000006-faest/potluck/rust/docs/testing.md#erasure-and-durability) of note 000006. The guard sets the MXCSR exception flags while the call runs, as [note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#mxcsr-dependent-timing) advises for Ice Lake. On return it clears registers, the stack and the padding of the returned value. The [speed records](results/README.md), `results/fuzz.md` and the timing rows of inner functions come from builds whose guard leaves that padding. `tests/residue.rs` in `mqom-threshold` makes these calls on a stack filled with a known pattern and searches registers and the stack, and also freed memory for the rounds, splitting and the encoding of shares. Clearing the padding of the bytes returned by value a second time must leave them unchanged. A single signer's key and presignature are returned by value, and moving them leaves copies behind.

On some cores, the time of compiled code depends on data even when its branches and addresses do not depend on secrets. [Note 000002](../../000002-fast-p521-p384/writeup/A-lifting.md#processors) lists these effects and advises disabling speculative store bypass (SSBD) on Ice Lake and Granite Rapids, but not as a fix on Zen 3 and Zen 4. On this code the setting removes the difference on Granite Rapids and [leaves some on Zen 4 and Zen 5](../bench/ct/README.md#timing).
