# aggregate-verify

This crate is the verifier for two-layer Moraine, an aggregate of ML-DSA-65 signatures, and for four of its variants: the ring digest, the tree, the form near category 3 and the form for unregistered keys. It registers a list of keys, opens a header, checks a single signature and checks aggregates. It checks only the outer proof; inner and middle proofs are handled by `aggregate-prove`. The design is given in the [specification](../../../specs/moraine-two-layer.md), with [a separate specification](../../../specs/unregistered-keys.md) for unregistered keys, and is explained in the [page](../../../ideas/aggregate/moraine-two-layer.md).

## Running

    cargo run -p aggregate-verify --example demo
    cargo test -p aggregate-verify
    cargo test -p aggregate-verify --features vector
    python3 tools/test-mutants.py aggregate/verify

The package [aggregate](../api) contains the provers' calls, the benchmarks, and the command that regenerates the tables and the pins.

## Obligations of the caller

The theorems depend on the following obligations of the caller ([scheme, section 11](../../../specs/moraine-two-layer.md#11-what-the-caller-must-ensure)). For each of the first four items and the item on honest keys, tests exercise the obligation both kept and dropped ([callers.rs](../../experiments/attacks-moraine/tests/callers.rs), [callers_lists.rs](../../experiments/attacks-moraine/tests/callers_lists.rs)).

- The caller obtains the identifier of a header from a source that it trusts to have registered the intended list, selects it by its own rule and never by what the sender names, and looks up, together with it, the need and the names of the returned indices. Only the caller's own call of `verify` or `verify_each` counts, never a verdict taken from the sender.
- A drawn salt is uniform, belongs to one list only, and is kept secret until that list is fixed. Calling `register` again with a new draw gives a different identifier. This is why the source, before it answers, stores the header under the form, the salt kind, the keys, their order and their weights, and returns that header again for this list and no other. The caller may hedge the draw with a hash of the list and fresh bytes. The crate does not form that hash. No test exercises the hedge, or the group and term from the next item.
- Each message names its chain, epoch and round, since an identifier can be reused. For a quorum, if a key may serve several lists or thresholds, the message starts with the 64-byte hash of group, term, list and threshold named in the specification. Otherwise a vote counts in all of them. Signer and verifier each make this hash themselves, or the verifier copies it, with the threshold, from the record that gives the identifier. From their generation on, the keys sign nothing else under the context, only one encoding is used for it, and a record names its application ([records.rs](../../experiments/attacks-moraine/tests/records.rs)). A need that is met on a pair list establishes a quorum only if that list has one message, and weights of two pair lists do not add.
- Indices identify keys rather than parties: without a proof of possession, a party can list another party's key. Register rejects a repeated key, which means such a copy stops the list or, if it is listed first, excludes the owner. This cannot happen if intake requires each key to sign the names of its owner and of this intake, under a one-to-one encoding that is the same at each intake and under a context that the key uses for nothing else from its creation on. An owner keeps a current key for each intake.
- No call refuses a [blank](../../../specs/definitions.md#blank-keys) key, under which anyone signs. The caller tests each key with `mldsa::listed::filled`, at intake and before it calls `register` or `rebuild`, and refuses a key for which it returns false. For unregistered keys it makes this test on each key that it picks.
- An honest key is used only for signing. Any other use of its secret counts as corruption.
- Stored keys, headers and records are matched against one chained digest of the store each time they are read, and a read that fails halts the step. Otherwise a line of intake that reads back as filled with bytes 0 or 255 holds a key for which anybody can sign ([filled_line.rs](../../experiments/attacks-moraine/tests/filled_line.rs)). If the store of an intake is lost, or may be stale or copied, the intake takes a new name, a new identity key and an empty store.
- An identifier does not expire. For a quorum, a record has a group and a term, and the verifier serves no term under a floor that no restore sets back.
- For the tree ([section 6](../../../specs/moraine-tree.md#6-what-the-caller-must-ensure) of its specification), the checks of one application all pass the same `max_depth`, since anyone can prove a set again at a greater depth. Over the life of all lists of this form, at most 16,384 honest keys are listed. The bound gets weaker as levels and keys are added. The default depth of 7 is based on a cost model. Under the errors of the inner premise, the bound supports depth 3 or less at 16,384 keys ([supported depth](../../../security/recursion-tree.md#supported-depth-at-concrete-parameters)).
- For unregistered keys, the caller chooses each key and message as its policy dictates, and counts signers by distinct keys (or by places, as section 8 allows), not by entries. The three tops of the pair tables are trusted constants ([sections 2 and 8](../../../specs/unregistered-keys.md#8-what-the-caller-must-know)). For a quorum, the caller holds the list with its weights and threshold, computes from them the 64-byte hash where messages contain it, and counts only keys of this list, each once. Where it counts keys rather than places, it rejects a list that repeats a key, which no call checks, and its intake gives no key a second line. Section 8 states the consequence of a copy that is listed first. The quorum holds for one message only if each counted key has an entry on that message.
- The caller identifies an aggregate by its statement (for unregistered keys, by the set of its entries), never by its bytes, because anyone can change those bytes without invalidating the aggregate.

## Layout

The circuits of [aggregate-circuits](../circuits) are described by the files in `tables`. A file takes its name from its version byte and its system byte (`a-lc` for a middle system of the tree).

| File | Content (outer proof, section 6) | Bound to the system's key by |
|-|-|-|
| `.kinds` | the prefix of the key | hashing at loading |
| `.pieces` | the digests of the matrix words | hashing at loading |
| `.trc` | the term list, packed (`src/table/decode.rs`) | loading, which tests its SHA-256 against `src/pins/digests.rs`; a test computes the pieces from each list |

The following table gives, for each step of the specification, its location in the source.

| Specification | Where, under `src/` |
|-|-|
| Register, Rebuild, Open, Verify | `two_layer`, `ring`, `tree`, `level3` in `api/` |
| VerifyEach; VerifyAny | `two_layer` and `ring`; `any_keys::verify` |
| Scheme 4, 5, 7 | `api/message.rs`, `key_list.rs`, `register/`, `header.rs`, `messages.rs` |
| Scheme 9, steps 1 to 5 | `verify_with` in `forms/two_layer.rs`, with `Entry::read` (4) and `Asked::covered` (5) |
| steps 6 to 8; 9 and 10 | `proved`, `payload_of`; `System::check_with_accumulator` |
| Outer proof 1 to 4 | `field.rs`, `subfield.rs`, `outer/embed.rs`; `inner_hash.rs`; `oracle/`, `outer/rounds.rs`; `outer/points.rs` |
| Outer proof 6 and 8 | `systems/`, `table/`, `pins/`; `table/accumulator.rs`, `messages::table_with` |
| Outer proof 7, steps 1 and 2; 3 | `start` in `outer/steps.rs`; `lincheck::front`, `keccak_layers.rs` |
| steps 4 to 6; 7; 8 | `batch`; `opening::rounds`, `stacked`, `close`; `Rounds::finish` |
| Tree, variants, unregistered keys | `forms/tree.rs`, `forms/level3/`, `forms/any_keys/` |

## Formal verification

The default build of `two_layer` refines the [model](../../../lean/Aggregate/Built/Statement.lean), with SHA-512 replaced by an arbitrary function. [lean/ties/Refine/Aggregate](../../../lean/ties/Refine/Aggregate/Statement.lean) states the claims. Each claim says that the call returns, without panicking, on all input bytes and on values that these calls made. The claims about loading, checking and the games also assume the premise set out below, and those about `register` and `rebuild` work in a model that includes ExpandA of FIPS 204, the absent key and the code's commitments.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| `Message`, `PairList::new`, `Id`, `Signers` | `refines` (Made to Compared) | M' of FIPS 204, lists of pairs, accessors |
| `load`, `load_for`, `Header` | `refines` (Loads, Read) | the pinned numbers, and each loaded system is the model's |
| `open`, `verify`, `verify_each` | `refines` (Opened to Refined) | Open and the outer check, with results and kinds of refusal |
| `oracle::plain` | `refines` (Apart, Refined) | distinct calls of the outer hash hash distinct bytes; salts and matrices are not covered |
| `register`, `rebuild`, `check_signature` | `refines` (Registered, Rebuilt, Screened) | Register, with the kind and the indices of each refusal; Rebuild, for the header and the keys of its result and not the tree of shards; Verify_internal with SampleInBall cut at 256 bytes, or at 136 for an $`M'`$ over 71 bytes |
| the calls above, in the game | `carried` | the model's classical game, with the outer hash on structured inputs and the whole table of matrices |
| the same, with `register` | `carriedWhole`, `bound`, `counts` | the model's classical bound on demand, with SHA-512 as a random oracle, and the calls of its reductions |
| the same | [`onCalls`](../../../lean/ties/Refine/Aggregate/Proof/OnCalls.lean) | that bound with a last term that reads the built circuit: a collision, a false fold or an accepted inner proof with no good table, among calls of the inner hash chained from the list's salt; this term has no reduction on the fixed hash |
| `load`, `load_for` | [`unhashed`](../../../lean/ties/Refine/Aggregate/Proof/OnCalls.lean) | the same systems load under each function in place of SHA-512 |
| the game with `register` | [`Witness.moves`](../../../lean/ties/Refine/Aggregate/WitnessMoves.lean) | a control: hash calls, signatures, corruptions and salts reach the adversary, and none excuses a pair under an honest key on a fresh message |

The cut on SampleInBall ([bounds on bytes](../../../lean/BOUNDS.md#s4)) enters no claim other than the one on `check_signature`. The bounds in the game hold for any limit on the loops of honest signers, and their EUF-CMA term has the standard's verifier with no limit. Scripts prove the two premises about files in the kernel, over the files' bytes. The first states that the packed lists decode to the plain lists (`lean/ties/test/aggregate-unpack-run.sh`). The second states that the three tests of the built circuit hold on these lists, which `bound` assumes (`lean/run/aggregate-kernel.sh`; [premises tested by programs](../../../lean/BOUNDS.md#premises-that-a-program-tests)). The crate's tests and a run of the translated code (`lean/ties/test/aggregate-run.sh`) back the loading of the files in `tables` and the acceptance of honest proofs. The cases of that run include accepted aggregates for eight of the twelve systems. A further run ([`lean/ties/test/aggregate-register-run.sh`](../../../lean/ties/test/aggregate-register-run.sh)) registers a stored list of 256 keys under a drawn salt and then accepts the aggregates for that list. No theorem carries the game through to an accepted aggregate.

Outside the proofs are the features `vector` and `clmul`, the other forms, SHA-512 in `ext.rs`, the file accessors, `sort_keys`, the compiler, the translators with their models of the standard library, and stack and heap sizes. The proofs detect every one-line change that alters the translation (the changes listed in `mutants.tsv` and 20 seeded ones, by `python3 tools/mutants.py aggregate-verify Refine.Aggregate.Main --auto 20 --seed 1`) except five seeded ones. Of these, one keeps all values, two refuse more files at loading, and two change hashes of which the proofs show only that they return ([reasons](../../tools/mutants-survived.tsv)). A shape check in `outer::shared`, which [flat-verify](../flat-verify) uses, lies outside these claims; without it the proofs on flat-verify fail (`mutants-shared.tsv`).

## Tests

The suite runs the [shared vectors](../vectors), whose rejected proofs each name the check that rejects them, along with the known-answer tests of the specifications. All 56 outer systems are loaded, and some of them accept a stored proof. A long test of [the provers](../api) creates a proof under each of the 56 systems; the default build and the builds with `clmul` and `vector` accept each one on the signed message and reject it on a different one. `tests/mutants.tsv` records source changes that make a test fail. `tests/laws.rs` tests that the file accessors give the files of the twelve two-layer systems and return on all 59 rows of the table of files, as the proofs suppose.

## Builds and limitations

- The default build is portable and free of unsafe code, apart from the crate sha2, which selects its own kernels at run time. There, registration on the module digest is single-threaded and hashes 2^22 rows per shard. On a Xeon 8488C it needs 57 s for up to 256 keys, 95 s for up to 1,024 and 240 s per shard of 4,032 ([timed run](runs/register.txt), from [examples/register.rs](examples/register.rs)); built for that processor, registration at 256 keys needs 51 s.
- With the `clmul` feature that code stays in place, and one small module with unsafe code calls on the processor's carry-less multiplication, making a check about seven to eleven times faster ([rows](../../../benchmarks/designs/moraine-two-layer.md) with build = clmul and portable). Any crate of the program can turn this feature on for every caller, and `VECTOR_BUILD` then stays false. `CLMUL_BUILD` is true under both `clmul` and `vector`, and false only in the default build ([tests](../api/tests/builds.rs)). No crate can change the builds of [verify-portable](../verify-portable), which has no feature, or of [verify-clmul](../verify-clmul), which lacks `vector`.
- Enabling `vector` adds kernels with unsafe code, plus scratch memory that a loaded system retains from one check to the next. At load time, every kernel a check uses is compared with its plain form or with known values. As Cargo unifies features, one crate that turns `vector` on alters the build for every caller; `VECTOR_BUILD` reports whether it is on. On AArch64, the carry-less instruction PMULL is used only when the build target includes AES; `check.sh` makes such a build for the cortex-a72 processor, with `clmul` and with `vector`, on a machine able to stand in for it ([configuration](../../Cargo.toml)). Under this feature the tests on a two-shard list and on the larger pair tables are run, and other builds run them only on request; in the default build `cargo test --release -p aggregate-verify --lib -- --ignored` needs 16 to 24 minutes.
- Any system that fails a load-time test, or that `load` was not asked to load, is left out, and its aggregates are rejected as Unsupported. Since the aggregator picks the system, callers whose verdicts must agree do not check anything under a header before `Systems::serves` holds for it (`Systems::whole` for unregistered keys)<sup>[measured](../../experiments/attacks-moraine/tests/callers_lists.rs)</sup>.
- Single-signature checking follows the mldsa crate, which reads no more than 256 bytes for SampleInBall, and for an $`M'`$ over 71 bytes the check also holds it to the circuit's 136. If a key's ExpandA runs past that crate's bound, the key is Short on the module digest in the default build, and registers on the other digests and under `vector`. Either case occurs with negligible probability.
- Rebuild is as costly as Register on a list of the header's count, and it rejects any other count before building a table ([`rebuild_with`](src/key_list.rs)). Near category 3, Register rejects a hashed salt as SaltKind, and Rebuild refuses a header whose salt words equal the hash of the list in its order, for any version byte and irrespective of its five unused bits. The check guards against mistakes and nothing more; a drawn salt is still trusted. Because the header in the other forms does not record how its salt was made, a successful Rebuild says nothing about the salt<sup>[measured](../../experiments/attacks-moraine/tests/callers_lists.rs)</sup>; a holder who expects a hashed salt runs Register with `Salt::Hashed` and compares the identifiers.
- Calls are not constant-time: all inputs are public.

## See also

[Page](../../../ideas/aggregate/moraine-two-layer.md), [translation](../../../lean/ties/Rust/AggregateVerify).
