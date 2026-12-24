# The recursive design's proofs

This Rust workspace implements [the recursive design](../../../notes/systems/recursive-design.md): the prover and verifier of [the self-verifying proof](../../../notes/recursion/self-verifying-proof-format.md), its [sixteen circuits](../../../notes/recursion/self-verifying-proof-relations.md), the two [inner proofs](../../../notes/short-proofs/recursive-inner-proofs.md), and a test ledger. It covers the 81 kB variant, which the code calls `seeded`, and [the three variants without the polynomial-multiplier test](../../../notes/short-proofs/self-verifying-proof-coding.md): `johnson`, `cube-root` (the 128 kB variant) and `unique`.

| Crate | What it holds |
|-|-|
| `prover` | Fields, hashes, the block constraints, the narrow and wide provers, the fold, the decider and the registry key. `cx.rs` builds circuits, `verify.rs` is the verifier, and `node.rs` is the frame that every circuit shares. The same code verifies a proof, fills a table and lays out constraints |
| [`inner`](inner/README.md) | Epoch trees, and the history, service and list proofs |
| [`ledger`](ledger/README.md) | Notes, keys, [the signer](../../../notes/signing/recursive-hash-signer.md), bundles, blocks, a validator, and the witnesses of all the relations |
| `circuits` | The compiler of the relations, and the programs that join the other crates |

The shorter proofs by [compact encodings](../../../notes/short-proofs/proof-codecs-split-merge.md) and by [one word per symbol](../../../notes/short-proofs/folded-row-per-level.md) are options of the same code, in `codec.rs`, `word.rs` and `shorter.rs` of `prover`, and have [a folder of their own](../../short-proofs/proof-codecs-split-merge/proofs). So are [plain hash calls](../../../notes/short-proofs/plain-hash-calls.md), which `Shape::on_plain_calls` selects and [another folder](../../short-proofs/plain-hash-calls/prover) tests.

## The prover

| Files in `prover/src` | What they hold |
|-|-|
| `region.rs`, `lane.rs`, `product.rs`, `rings.rs` | The regions and tables of [the ring proofs](../ring-proofs/) |
| `simd*.rs`, `field.rs`, `hash.rs` | Vectors of 512 bits on each instruction set; the two fields; BLAKE3, BLAKE2b, Keccak and the transcript |
| `shape.rs`, `block.rs`, `matrix.rs` | The sizes of a proof, the narrow block, and tables, matrices and circuit files |
| `encode.rs`, `pcs.rs` | The Reed–Solomon encoding, hashed eight rows at a time while it is in cache, and the Merkle trees |
| `bits.rs`, `prove.rs`, `wide/` | The narrow zero check, the rest of the narrow prover with the openings, and the wide prover |
| `parts.rs`, `registry.rs`, `fold.rs` | The matrices compiled to one product for each row and block, the key and the decider, and the prover of the fold |

A prover refuses a table that fails a constraint. It stops at the challenges that [the hiding proof](../../../notes/zero-knowledge/proof-cycle-node-hiding.md) bars, and a step then tries again, up to eight times. A step without masks draws nothing at its first try, and [salts](../../../notes/systems/honest-prover-completeness.md) the later ones. A masked step expands its draws from its input, the system's generator, a secret of the host and a digest of the code. Our programs put constants in place of the last two, `timings DIR payment` fixes all of them, and nothing is wiped from memory.

`tests/frame.rs` has forgeries against the frame, the fold and Check, each stopped by one check alone.

Five programs use this crate alone. `cycle` runs the recursion with small relations in place of the ledger's, and `frames` prints what each frame takes. `bench` times the provers, or the decider and the fold if it is given `DIR`. `child_costs` and `lengths` serve the shorter proofs.

## Where the circuits come from

A circuit has a frame and a relation. The frame verifies the children and folds their claims, and `node.rs` lays it out. The relation is not written in Rust. [A Lean program](../../../lean/systems/recursive-machine-checks/tools/) prints the very statements that [the mechanical checks](../../../notes/systems/recursive-machine-checks.md) look for, as lists of operations, and `compile.rs` turns these into constraints. Each operation asks for some constraints on columns and on unknown forms. A linear constraint with an unknown in it defines that unknown and disappears, and the unknowns that remain get a word of the table. What they became is the advice for the check, which trusts neither program.

The frame is written once, against the builder `Cx`, which has three modes: it computes with values only, or also writes them into a table, or records each operation as a constraint. `verify.rs` and `node.rs` take their words, calls and adders in the order in which Lean's two texts of the verifier name them, so a list of what was taken is all the advice that those checks need. Constraints over $K$ are packed three to a row. `Frames::step` makes one recursive step, and `bin/cycle.rs` runs all sixteen frames with small relations written directly against `Cx`.

The lists are stored in `parts.tar.xz`, so the circuits can be built without Lean.

## Running it

The code needs Rust, and g++ for the inner proofs' kernels. It uses AVX-512 with GFNI and VPCLMULQDQ when the compiler targets them, otherwise AVX2 with carry-less multiplication, and [NEON](../neon/) on AArch64, where the feature `no-clmul` does without PMULL. That build needs `RUSTFLAGS="-C target-feature=+aes"`. All give the same bytes. The code is not constant-time: filling a table branches on the witness, and the build without GFNI also reads tables at addresses that depend on it. The narrow prover runs on one thread, unless the variable `THREADS` asks for more.

    export RUSTFLAGS="-C target-cpu=native"
    cargo test --release
    cargo test --release -p prover --features feed --test checks   # a forgery for each check of the verifier
    sh circuits.sh seeded DIR      # writes the circuits into DIR, and prints circuits-seeded.out
    target/release/chain DIR 70 0  # a chain with real proofs of all sixteen circuits
    target/release/routes DIR 7700 # plans merges and cuts on random lists, with proofs taken as given, as in routes.out
    sh checks.sh seeded DIR        # Lean: exports the parts again, and runs the two checks, as in checks.out

For each id, `DIR` gets the circuit `c.ID`, the advice `a.ID` and `t.ID`, and the plan `w.ID` by which the prover fills the relation's words. The bit matrices are in `k`, and the registry key is in `key`. The files take about 0.7 GB.

The other three variants take their names in place of `seeded`. Their sizes are in the files `circuits-*.out`, and [`checks.out`](checks.out) has the checks, which take about 20 GB of memory. They cover all variants but `unique`, for whose shapes Lean has no certificate.

| Program in `circuits` | What it does |
|-|-|
| `lay` | Compiles the parts and writes the circuit files |
| `chain`, `agree` | Run the ledger with real proofs. Given Lean's validator, they compare its verdicts with ours, as in [these runs](../../systems/recursive-machine-checks/) |
| `routes`, `tables` | Test the steps' witnesses on the relations, without proofs. `tables` also tries witnesses that break one check each, as in [`tables.out`](tables.out) |
| `cheaters`, `flips`, `solver` | Cheating provers, [flipped bits](../../recursion/recursive-build-census/), and a solver that finds what the constraints force, as in [these runs](../../recursion/self-verifying-proof-format/) |
| `join_faults`, `sealing` | False steps for [merged absence proofs](../../../notes/sets/absence-proof-merging.md), and the tests of [the seal's completeness](../../short-proofs/seal-completeness/) |
| `shorter` | The registries with shorter proofs |
| `timings`, `wallets` | [The times of the build](../../systems/build-timings/), and the steps and times of larger payments and older notes |
