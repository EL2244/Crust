# Prototypes of the sealed-cell and standard-parts designs

This Rust workspace implements [the sealed-cell design](../../../notes/systems/sealed-cell-design.md), [the standard-parts design](../../../notes/systems/standard-parts-design.md) and [the flat authority proof](../../../notes/signing/flat-authority-proof.md). All three use the proof system of [the cell prototype](../cell-prototype/), whose crate `step` holds the recursive step, the registry and Check. The run scripts and their outputs are in the folders of the three pages: [sealed-cell](../../systems/sealed-cell-design/), [standard-parts](../../systems/standard-parts-design/) and [flat](../../signing/flat-authority-proof/prototype/).

| Crate | What it holds |
|-|-|
| `values` | Hashes, commitments, notes and facts under either design's suite, outside the circuit and inside it, the value proof P and the preimage-proof signer |
| `authority` | The Signer, Au0, Au, J and Arr, chains and joins, and the joined and single-proof variants |
| `flat` | The flat authority relation, for any signature check |
| `rows`, `mldsa` | The ML-DSA-87 check in a region, built from [`signature-rows`](../signature-rows/), the proof A, and the option behind Au |
| `tower` | The merging steps of both designs, the registry, the planner and the seal |
| `seal`, `program-test` | The one-layer seal, and the test that compares its programs with the second verifier |
| [`kem`](kem/README.md), `scan` | The KEM slot, and its benchmarks. `scan` is built on its own, since it links other implementations of ML-KEM |
| `trie` | The nullifier trie, its witnesses and the pruned check |
| [`ledger`](ledger/README.md) | Transactions, blocks, the validator, the mempool, the wallet and a model of the device |
| `reference` | A second verifier, written from Appendix G of the standard-parts design, which depends on no other crate |
| `proving`, `proof-tests` | Start-up tests and the generator of masks; tests of the verifier, the constraints and hiding |
| `check` | Writes the circuits in the format that [the Lean checkers](../../../lean/systems/sealed-cell-design/) read |

The code needs clang, gcc with OpenMP, Python 3 and AVX-512 with VBMI2 and VPCLMULQDQ. The wide steps and the one-layer seal also need GFNI.

    export RUSTFLAGS="-C target-cpu=native" RUST_MIN_STACK=268435456
    cargo test --release --workspace -- --test-threads 1

Every check has a name, and a test can delete it. The feature `base/strict` removes that switch and the other hooks for tests, and sets a word of `reg`. Without it, deleting a constraint or a test of Check changes `reg`, while deleting a rule of the ledger or of the seal's checker does not. An attack must be refused by the intact rules, and must succeed once the checks that it names are gone. Attacks run on the relations directly, and again through provers that are forced to run on the false witness.

The hiding circuits of the sealed-cell design have a *simulation trapdoor*: they also accept a preimage of the all-zero digest. Nobody generates a secret, but whoever found such a preimage could forge proofs. The provers, the signer and the sealer are not constant-time.
