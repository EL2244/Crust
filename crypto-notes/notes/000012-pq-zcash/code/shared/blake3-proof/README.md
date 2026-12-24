# A proof system for BLAKE3, and payments built on it

This Rust workspace implements [a hash-based proof system for BLAKE3 compressions](../../../notes/short-proofs/blake3-leaf-proof.md), over $\mathrm{GF}(2^{192})$. On it we build circuits that check hash-based signatures and payments, and proofs that merge other proofs. The code says *leaf* for a wallet's proof, *node* for a merge proof and *shape* for a proof's parameter set.

| Crate | What it holds | Programs |
|-|-|-|
| `prover` | The circuit builder, the prover, and a verifier that runs directly or as a circuit. [The product lane](../../../notes/signing/product-lane-signature-proof.md) adds arithmetic modulo ML-DSA's prime, and [families and the gate](../../../notes/zero-knowledge/hidden-selector-child-proof.md) hide which circuit ran | `leaf`, `aggregate` ([examples](../../short-proofs/blake3-leaf-proof/counts.sh)), `shape_bits SHAPE` |
| `base` | Hash domains, small gadgets, and a way to name a check so that a test can delete it | |
| `stamp` | [Merging proofs, and cutting payments out of a merge](../../../notes/recursion/subset-closed-stamps.md), which [a driver](../../recursion/subset-closed-stamps/prover/) measures | `tower test`; `export` and `assign` write circuits and tables for the Lean checkers |
| `walk` | [Walk signatures](../../../notes/signing/walk-signatures.md), a few-time scheme, with key policies and threshold signers | `costs`, `device/cycles.py` |
| `auth` | Circuits that check walks, [hypertrees](../../../notes/signing/ladder-hypertree-signatures.md) and [the preimage-proof signature](../../../notes/signing/one-call-device-signatures.md) | `counts`, `one_call` |
| `payment` | Notes, transactions, validator rules and the wallet's circuit, with [routed nullifiers](../../../notes/sets/routed-nullifiers.md), whose sorted trees hold 192-bit values here. A class of circuits with the field `bus` set adds [masked-sum balance](../../../notes/commitments/masked-sum-balance.md) | `leaf_counts`, `bench` |

## Running it

You need Linux, AVX-512 and carry-less multiplication. `Cargo.lock` pins the outside crates, and `auth` also uses [the reference signer of the hypertrees](../../signing/ladder-hypertree-signatures/reference/).

    export RUSTFLAGS="-C target-cpu=native"
    cargo build --release
    cargo test --release -- --test-threads=1

The tests need one thread because `auth` selects its signer for the whole process. Set `RAYON_NUM_THREADS=1` for single-core timings. `walk/device/cycles.py` runs on [the Cortex-M4 emulator](../cortex-emulator/), and needs gcc, clang, llvm-nm, llvm-objcopy, Rust's `rust-lld` and the Python package blake3.

The feature `tower` of `prover`, `base`, `stamp` and `walk` switches to the tweak families, the fold and the table of levels in Section 1 of [the tower theorem](../../../notes/recursion/tower-theorem.md). [The registry design's prototype](../../systems/registry-specification) builds with it and tests it.

Saved outputs end in `.out`. The means and toy forgery rates in `walk/costs.out` are sampled. Hiding proofs draw randomness from the operating system, so their lengths vary between runs.

## Where it stops

The code is not constant-time. Recursion uses [the random-oracle heuristic](../../../conventions.md#from-proofs-to-witnesses), since a circuit computes the proof's hash. Inputs from [the transparent pool](../../../conventions.md#the-ledger), the ledger's public coins, carry a hash of the address and the transaction where a signature belongs, which anyone can compute. A chain starts empty, and `bench` inserts its test notes into the tree instead of minting them.
