# aggregate-flat-verify

This crate verifies flat aggregates. Such an aggregate is one hash-based proof, containing no inner proof, that all the signatures in a set of ML-DSA-65 signatures verify. `verify` either rejects an aggregate or accepts it and returns the set indices. None of the code runs in constant time, as all inputs are public.

Three builds share the source in this folder:

- this crate checks the whole forms at category 1;
- [flat-verify-203](../flat-verify-203) checks the whole, half and registered forms at category 3;
- [flat-verify-registered](../flat-verify-registered) checks the registered form at category 1.

[The page](../../../ideas/aggregate/aggregate.md) describes the design. [The specification](../../../specs/moraine-flat.md) lays out the steps, and [its appendix](../../../specs/moraine-flat-registered.md) does so for the registered form.

## Caller's obligations

The caller is bound by the requirements of [section 10](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure) of the specification:

- It trusts its list of keys or, in the registered form, the identifier that an honest run of Derive on the intended list returned. It picks the identifier by its own rule, never by the word of the sender, and a name or a value of `kd` is no identifier. No call reads names of parties, weights or a threshold. A caller that holds only an identifier takes those of this list from the source of the identifier, and looks them up together with it.
- It names the form and encodes each message as the $`M'`$ of FIPS 204, under a dedicated context, on a message that names chain, epoch and round. No call tests the form of $`M'`$. Where a key may serve several lists or thresholds, each message opens with the 64-byte hash of group, term, threshold and the list's keys with their weights in list order, as the specification defines it (in the pre-hashed form the hashed body opens with it, and signer and verifier hash the body themselves, to 64 bytes); failing that, one vote counts toward each of them. Each signer forms this hash from the list and threshold for which it approves. The verifier forms it from its own list and threshold, or takes it, with threshold and weights, from the record that gives the identifier. The keys sign nothing else under that context, in either form, in any application and from their generation onward. One encoding serves the context, no two applications share it, and a record identifies its application. Weights and threshold are positive, and the sum of the weights is under $`2^{64}`$. The set indices indicate a quorum for a message only if all of them have that message.
- The caller handles key intake. `Held::hold` and `KeyTable::derive` accept blank keys, equal keys and equal addresses. The caller refuses a [blank](../../../specs/definitions.md#blank-keys) key (one on which `mldsa::listed::filled` returns false) at intake and again before either call, and an index whose key needs no secret counts as corrupt. Intake refuses any address already taken, and it makes each key sign its owner's name and the name of this intake, since otherwise a copy that is listed first keeps the owner out. These signatures use an injective encoding shared by all intakes and a context that the key uses for nothing else from its generation onward ([section 10, item 2](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure)). Indices identify keys, not parties, and without the digest [one signature counts for two copies of a key](../../experiments/attacks-moraine/tests/flat.rs). For this reason the caller turns down a repeated key or, at unit weights, counts it once.
- On each read, stored lists, lines and records are compared with one chained digest of the store, and a read that fails halts the step (otherwise [a filled line](../../experiments/attacks-moraine/tests/filled_line.rs) yields a vote with no secret). An intake adopts a new name when its store is lost, or may be stale or a copy.
- Neither a list nor an identifier expires. For a quorum, a list has a group and a term, and a signer approves a message only if its epoch lies in the term. The caller of Verify serves no term under its floor. Among the lists or records of its own application and group at or above the floor, it takes the highest term whose range holds the epoch of the message, and refuses if there is none. Only its clock, its chain or the source raises the floor, never the message or the sender, no restore sets it back, and a caller with no floor stops until a trusted start.
- An honest key has no use other than signing, and a party relies only on its own call of Verify.
- All builds share one set of parameters and tables for each form, category and system byte.
- The whole and registered forms attest signatures. The half form attests nothing beyond the short $`(\mathbf{z}, \mathbf{r})`$, and acceptance in that form does not show that a signature exists. A key used in the half form must not also appear in any form that computes SHAKE inside a circuit.

[Tests](../../experiments/attacks-moraine/tests/callers.rs) at category 1 exercise the obligations concerning the identifier, the message texts, the addresses and reliance on the party's own call, with each obligation both met and broken ([the test scenarios](../../experiments/attacks-moraine/plays/callers_name.rs)).

## Building and running

    cargo run --release -p aggregate-flat-verify --example demo   # checks a published object
    cargo test -p aggregate-flat-verify
    cargo test -p aggregate-flat-verify --features threads
    RUSTFLAGS='-C target-cpu=native' cargo test -p aggregate-flat-verify --features vector
    cargo bench -p aggregate-flat-verify --bench rows
    FLAT_OBJECTS=/tmp cargo test --release -p aggregate-flat-verify --features threads --test vectors -- --ignored each_class

Each build has one of the features `gf128`, `gf192` and `gf256` as its default. The default build is safe and portable, apart from the crate sha2, which selects its own kernels at run time. Each call runs on the caller's thread. The feature `threads` turns on the methods of the trait [`Runner`](src/run.rs), which a caller uses to distribute jobs over threads. In the whole forms at category 1 the feature `clmul` enables the carry-less multiplication of aggregate-verify. The feature `vector` switches on `threads` and adds kernels for AVX2 and AVX-512, chosen by the build's target features; in the whole forms at category 1 it also turns on the kernels of [the outer verifier](../verify), which are chosen at run time. The full benchmark and the commands that regenerate tables and vectors are in [flat-prove](../flat-prove).

## Correspondence with the specification

Parenthesised numbers point to sections of the specification.

| Step | Function |
|-|-|
| Hold, Verify (section 3) | `Held::hold`, `Held::hold_bytes`, `verify`, which returns the set indices |
| Forms, system bytes, parameter sets (1, 7, 9) | `pins`; a pin is the parameter set of one class |
| Fields and hashes (2) | `e`, `fq`, `fp`, `transcript`, `tree`, `matrix` |
| The object, message 0 (4, 5) | `object`, `statement` |
| Steps 2 to 5 | `primes::rounds`, `primes::sides`, `sides`, `weights` |
| Steps 6 to 9 | `primes::Sides::require`, `link::rounds`, `link::check_leaves`, `link::tree`, `planes` |
| Step 10, the Boolean half | `boolean` |
| The opening (6); for the whole forms at category 1 (7) | `opening`; `aggregate_verify::outer::shared` |
| Derive, Verify of the registered form (8) | `registered::KeyTable::{derive, derive_bytes}`, `registered::verify` |
| Steps 4 to 13 of the registered form | `registered::{rounds, link, powers, records, opening}` |

## Verification

With their default features, the three builds refine between them the models of the [whole form at category 1](../../../lean/Aggregate/Flat/Statement.lean), of the [whole](../../../lean/Aggregate/Flat3/Statement.lean) and [half](../../../lean/Aggregate/Half/Statement.lean) forms at category 3, and of the [registered form](../../../lean/Aggregate/Registered/Statement.lean), with SHA-512 replaced by an arbitrary function. The dependencies `mldsa` and `ct` are translated under the flag `cfg(lean)`, as is done in all of the repository's refinement proofs; no code in this crate is behind that flag. [Refine/Flat](../../../lean/ties/Refine/Flat/Statement.lean), [Refine/Flat203](../../../lean/ties/Refine/Flat203/Statement.lean) and [Refine/FlatRegistered](../../../lean/ties/Refine/FlatRegistered/Statement.lean) state the claims. Part of each claim is that the call returns on every input and does not panic. For `formatted`, that guarantee is limited to messages of $`2^{30}`$ bytes or fewer.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| `Held::hold`, `hold_bytes`, `formatted`, `Messages` | `refines` | Hold with its refusals, and $`M'`$ |
| `verify` | `refines`, `refined` | the model's check, the set indices and the kind of each refusal |
| `KeyTable::derive`, `derive_bytes`, `registered::verify` | `registeredRefines`, `registeredRefined`; `refines`, `refined` in FlatRegistered | Derive and the check of the registered form |
| `boolean::table` and the files in `tables` | inside `refines` | the two diagrams hold the circuit's tables, by evaluation in the kernel |
| `Held::hold`, `verify` on `Messages`, `KeyTable::derive` and `registered::verify`, in the game | `carried`, `bound`, `wholeBound`, `halfBound`, `registeredBound`, `averaged` | the models' classical bounds, with SHA-512 as a random oracle on bytes; `carried` reaches the models' games, for calls of the model's hash |
| `Held::hold` and `verify` with no digest at category 1, in the game | [`boundOnDemand`, `pureBound`](../../../lean/ties/Refine/Flat/OnDemand.lean) | the classical bound at forgers that parse each call and draw blocks on demand, where those of the row above draw a whole function; the first also counts signing calls, and the second, for a caller that takes strings of the pure form alone, ends at Algorithms 1 to 3 of FIPS 204, hedged or deterministic |
| the calls in the game, with calls of the model's hash in superposition | `shadows`, `registeredShadows` | the models' quantum bounds, at their named reductions |
| `verify` on true statements | `Witness.completes` | where the keys can be held, the messages are one or one for each key, and one or more signers have valid signatures within the cap on SampleInBall and, under a digest, distinct addresses with pairs in a fixed table, some program makes an object that the code refuses with a chance of at most $`2^{-35}`$; no prover is named |

The bounds hold at each limit on the loops of honest signers. The cap on SampleInBall in `Witness.completes` is 264 bytes, or 136 in the registered form for a message over 71 bytes.

The claims accept without proof that the two table files coincide with the tables written out in Lean (`lean/ties/test/flat-tables.py` compares them), that `tables_hold` passes, and that the caller's views of keys and messages each return one answer. Hold and Derive run `tables_hold` and refuse if it fails, and no claim covers that refusal. The build duplicates the digest check of `tables_hold` with a second SHA-512 outside the proofs, and a source tree whose table files differ fails to compile as a result. [`lean/ties/test/flat-run.sh`](../../../lean/ties/test/flat-run.sh) runs the translated checks on the published sets of up to 64 keys, and on the two larger sets when they are named. For a registered set named with `:derive` appended, the translated Derive runs instead; budget about 100 core-minutes. Proofs common to the three builds are written only once, and `python3 lean/ties/test/flat-copies.py --check` checks that the copies agree.

The proofs exclude the features `threads` and `vector` (enabled when a program links the prover), the `vector` and `clmul` features of aggregate-verify (which another crate can switch on), the name of the failed check, SHA-512 in `ext.rs`, quantum adversaries on bytes, the compiler, the translators with their models of the standard library, and stack and heap sizes.

Of the one-line changes that alter the translation, those in `mutants.tsv` and 30 seeded ones per build (`python3 tools/mutants.py aggregate-flat-verify Refine.Flat.Main --auto 30 --seed 1`, with the analogous commands for the other two), the proofs or the compiler reject all but two. The survivors are a change to the space reserved for a list and a change to a test in `Header::apart` at a label that the verifier never passes. Direct calls of `Header::apart` lie outside every claim.

The tests work on published objects and report, for each modification or forgery, which check rejects it. [One of them](tests/maps.rs) runs an attack that would pass if both layers shared one map. Deleting any one check of an equation, root, nonce, address or end of proof causes a test to fail in some build of this crate, of the provers or of aggregate-verify.

## Limits

- Unsafe kernels are part of the feature `vector`, and Cargo unifies features: if a program links a flat prover, or enables `vector` or `clmul` of aggregate-verify, those kernels run in the program's checks. No test of this crate's own kernels runs at Hold, Derive or a check. Linking a flat prover switches on the features `threads` and `vector`, and the proofs cover neither of them. [`PROVED_BUILD`](src/lib.rs) reports whether they are off and, in the whole forms at category 1, whether `clmul` and `vector` of aggregate-verify are off too, so that a program can assert it at compile time. A program that must run the proved source links no flat prover and asserts it.
- The bytes of an object are not unique. In the whole forms at category 1, anybody can replace the last nonce using about $`2^{15}`$ trials on average, each of which the specification counts as one hash ([between 11,644 and 20,256 trials for four objects](../../experiments/attacks-aggregates/tests/flat.rs), each trial a full check). A certificate should therefore be identified by its key list, its bitmap and the messages of its set indices.
- The caller must bound message lengths: a check hashes each signer's message under that signer's key.
- A caller-supplied [runner](src/run.rs) written in safe Rust cannot alter a verdict. When two checks fail, the runner decides which of them is reported.
- A held key occupies 70 kB. In the default build, Derive runs on one thread. On a Xeon 8488C at [category 1](../flat-verify-registered/runs/derive-alone.txt) it needs 109 s and 0.04 GB for 64 keys, 150 s and 0.24 GB for 1,024, and 283 s and 0.90 GB for 4,096. At [category 3](../flat-verify-203/runs/derive-alone.txt) the times are 102 s for 64 keys and 281 s for 4,096. With only the `threads` feature on 8 cores, the figures are between 28 and 58 s and 0.16, 0.37 and 1.0 GB for these three sizes, 2.8 GB for 4,097 keys, and between 163 and 175 s and 3.7 GB for 16,384 ([category 1](../flat-verify-registered/runs/derive.txt), [category 3](../flat-verify-203/runs/derive.txt)). The times, written out by [`examples/support/derive.rs`](examples/support/derive.rs), are medians of five runs.
- Because the three builds have different fields and digests, a program that supports several of them links each of those builds.
- Accepted objects for 10 of the 42 classes are in the `data` folders: each form at 64 keys and, at category 1, one object at 256 keys and one unrounded object at 1,024. An ignored test, `each_class_has_an_object`, checks one object of each class, written by the provers' test with the same name. It derives ten lists in each registered build, which is why it should be run with `threads`. Another test checks that every class has the parameters set in the specifications.

**See also.** [Measured rows](../../../benchmarks/designs/moraine-flat.md), [translation](../../../lean/ties/Rust/FlatVerify).
