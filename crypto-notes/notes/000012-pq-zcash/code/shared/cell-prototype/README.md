# A prototype of the cell design

This Rust workspace implements [the cell design](../../../notes/systems/cell-design.md), which builds each transaction from identical *cells* that spend two notes and make two. By default it follows that page's *standard mode*, which calls BLAKE3 only through its public interface. Built with `--cfg keyed`, it follows the *keyed-data mode* of A.12. Appendix G there reports its tests.

| Crate | What it holds |
|-|-|
| `prover` | The proof system, over binary fields. A *shape* is a parameter set, and the program `bits SHAPE` prints its least soundness over the rounds, in bits, its capacity and its proof size. `shapes` searches for them. A shape's sixth field chooses the hashing: 1 for the standard mode, 0 or 2 for keyed data with ternary or binary trees, as in variant F of [the pinned level](../../../notes/recursion/pinned-folding-level.md). `src/tuned/` has the faster kernels of Section E.1 of [the hash-node design](../../../notes/systems/hash-node-design.md), which give the same bytes; `UNTUNED=1` selects the plain routines, and `phases SHAPE` times both. Regions and the product lane share their sources with [`blake3-proof`](../blake3-proof/), and `src/second.rs` folds claims on a region |
| `base` | Hashes, commitments, and a way to name a check so that a test can delete it. The feature `base/strict` turns these hooks off, and `step` then gives another registry digest |
| `sigrows` | [The preimage-proof signature](../../../notes/signing/one-call-device-signatures.md) and [the AES line signature](../../../notes/signing/aes-line-signatures.md), with circuits that check them. The ignored tests `print_vectors` and `print_hints` print `line_vectors.txt` and `line_hints.txt`, and the program `one_call` signs and checks from standard input |
| `stamp` | Merging proofs, and cutting transactions out of a merge |
| `cell` | The cell's circuit, the consensus and relay rules, and 168 attacks on them. Each attack must fail, and must succeed once the checks that stop it are deleted. `sh cell/attacks.sh` lists them, as in `cell/attacks.out` |
| `exclusion`, `exclusion-proofs` | The tries that show a nullifier to be new, with their circuits, a model check (sized by `DEPTH` and `RUNS`) and a chain with real proofs |
| `wirecheck` | A mechanical check for values that the circuits leave unconstrained |
| `delivery` | Keys, addresses, note encryption and scanning, on wrapped ML-KEM-1024 or on [our diversified KEM](../../../notes/delivery/lwe-diversified-addresses.md) at its Gaussian sets L34 and L35. `c/` has a C version that adds the set L24, and a Python version written from `src/l34.txt` and `src/l35.txt`. The feature `cross` tests the Rust against the C. `src/mk.txt` defines the wrapper. The Gaussian sets run the self-test of A.3 at first use, and the program `self_test` runs its slower forms |
| `wallet` | A model of the wallet and its signing device, run through random histories on an ideal ledger. The feature `crates` runs them through `cell` and `delivery` |
| `step` | The recursive step of [the hash-node design](../../../notes/systems/hash-node-design.md), which the sealed-cell and standard-parts designs also use, on the same prover |
| `end-to-end` | One test that joins the real signatures, proofs, tries, mempool and KEM (L34, or ML-KEM with the feature `mk`), without pruning |

[The three-hash ladder](../../quantum-proofs/three-hash-ladder/) gives the prover another block, and uses its mode with SHAKE256 as the oracle.

## Running it

The code needs clang, gcc, binutils, Python 3, AVX-512 with VBMI2, VPCLMULQDQ and GFNI, and some source files from [`../blake3-proof`](../blake3-proof/): the field, the exporter of matrices, the region and its two lanes, the tree of a merge and the program `leaf`.

    export RUSTFLAGS="-C target-cpu=native"
    cargo test --workspace -- --test-threads 1   # a long run
    sh counts.sh         # circuit and proof sizes, as in counts.out
    sh counts.sh keyed   # the same in the keyed-data mode, as in counts-keyed.out
    sh unpinned.sh       # proof sizes without the pin, as in unpinned.out
    sh times.sh          # times of proving, merging and validating, as in times.out
    sh delivery/run.sh   # rewrites that crate's vectors and outputs
    sh wallet/run.sh     # rewrites that crate's outputs

The program `registry_sizes` lists the tower's circuits with their shapes and matrix sizes, and `export` and `assign` write circuits and honest assignments for [the Lean checkers](../../systems/cell-design/circuit-checks/README.md). The programs `bench_*`, `cell_times`, `leaf`, `micro` and `kem` measure times, on one core if `RAYON_NUM_THREADS=1`. A comment in each gives its arguments. [Scripts beside the design's other code](../../systems/cell-design/bench) run them and the tests in both modes. The keyed-data tries come from [their page's code](../../sets/static-nullifier-exclusion/keyed-data). `cargo run -p base --example vectors` prints test vectors of the hashes, and `prover/c/constants.py` prints the field constants of `wide.c`. `edge` prints the edge vectors in `delivery/edge.txt`.

## Where it stops

The transparent pool is a placeholder, whose signatures are ideal: the verifier looks them up in a log that the signer keeps. The price of a cell follows a simple rule in place of the design's, moving by at most an eighth every 8 blocks. The line signature puts data in BLAKE3's key, which takes it outside the standard mode. In the keyed-data mode it has tweak family 13, and `base/src/lib.rs` has the other tweaks of A.12.

As in the design, the circuit has a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): it also accepts a preimage of the all-zero digest. Nobody generates a secret, but whoever found such a preimage could forge proofs.

Three extensions in `stamp` run only on small, insecure shapes: *tolls* pay aggregators, *trims* remove the digests that cuts leave, and *covers* merge block proofs. For the check `agg.pick.some`, the test shows only that it refuses a merge that picks no circuit for a child.

The Gaussian sets refuse key generation, Addr, Enc and Fill until the self-test of A.3 has passed, once per process (`delivery/src/self_test.rs`). `self_test l34 quick` and `self_test l34 slow` run its two forms, in about 3 s and a minute on one core. `python3 delivery/mutants.py l34 200` plants faults drawn by rule: of 185 that compile, the quick form notices 166, and the other 19 change no output on 10,000 cases (`delivery/mutants.out`), for the reasons in `delivery/mutants_kept.txt`. [The leak tests](../../../bench/ct/README.md) cover Dec, the sampler and key expansion of the Gaussian sets.

The wallet's random histories miss some faults. Six histories reach 453 named checks. For each we made a mutant that deletes it (in two cases together with a check that implies it), and 145 of the mutants survive 40 histories. `wallet/src/aimed.rs` aims a case at each survivor: usually an input that violates the check and is otherwise in order, or two calls that differ in a single hash input, and in roughly 25 cases a property of honest results or of random runs. The cases catch 136 (`wallet/aimed.out`). For each of the other nine, `wallet/mutants_kept.txt` names the rule that covers it; the last nine lines of `aimed.out` show the case failing once both are deleted. Such a case demonstrates that a rule has an effect, yet leaves open whether a guarantee requires it.

Some of the survivors are reached by two other runs. The 400 operations of `wallet/custody.out`, limited to keys, enrollment and the device, detect five of ten such survivors. The privacy tests find a leak under 14 of the 36 that concern coins, keys of notes, fillers and order (`wallet/games_deleted.out`). The model of retries leaves out joint payments, network upgrades and fee caps. The top of `wallet/src/left_right.rs` explains how to read the privacy tests in `wallet/games.out`.
