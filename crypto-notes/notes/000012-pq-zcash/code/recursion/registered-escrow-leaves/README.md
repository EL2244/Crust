# Aggregating wallet proofs that encrypt their own witnesses

`seal/` is a Rust prototype for [the page of this name](../../../notes/recursion/registered-escrow-leaves.md). It implements the wallet proof of mode 1, registration, the recovery of a key from two responses (Lemma 3), and a block proof, on demonstration circuits. The wallet proof and the block proof are modules of [a shared crate](../../shared/escrow-ledger-seal/), which also runs them on a ledger's relation. In the code a wallet proof is a *leaf*, and the block proof is the *seal*.

The wallet proof weights its rows and glue constraints by inverses rather than by the powers of Section B, and draws the challenges for the glue from GF(2^128). Section J says how this changes the bound; the Lean theorems do not cover it.

The prototype's block proof differs from that of Section D, and the page's theorems do not cover it. It works in GF(2^128) throughout, and proves the permutation bit-sliced across 128 wallet proofs, so all of them must open the same positions. The round errors that it prints are computed from its parameters, without a proof.

Registration uses 64-byte secrets, where Section C uses 32. It hashes them with neither the salt nor the index and digests its table in two levels using a context string; the bound for this form is in Section J. There is no activation here: `seal_bench` uses one unopened secret as a wallet's key, and a cheating wallet could pick that secret outside the query log.

Randomness is seeded, and the 128 wallet proofs repeat a few wallets. Vis, the reduction's decoder that reads the ciphertexts from the aggregator's oracle queries, tries one candidate per coset in place of list decoding. To exercise the simulator, some tests use a separate class with a planted simulation trapdoor. The code needs x86-64 with AVX-512, and is not constant-time.

## Running it

In `seal/`, build with

    RUSTFLAGS="-C target-cpu=native" cargo build --release --features w512

The feature gives 512-bit tree nodes. Without it the tree is ternary, with 360-bit nodes.

`sh checks.sh` runs every program on example arguments, and writes `NAME.out`. It filters out the timings, so these outputs hold sizes, errors and test results, and `timings.py` collects the times. The argument `mode` chooses how a column is hashed, and is unrelated to the page's modes: 0 is salted, 1 masks the column (for 360-bit nodes only), and 2 masks its digest.

## Files

- `seal/src/circuit.rs`, `shape.rs` and `registration.rs` hold the demonstration circuit, its witness and decryption, and the registration proof.
- `seal/src/bin/tests.rs` tests registration, the wallet's relation, cheating provers, replay, sessions, masks and witness indistinguishability. The outputs for the two node widths are `tests.out` and `tests_360.out`. The case `chosen key` is a control, in which the prover picks the mask key and passes.
- `seal/src/bin/leaf_bench.rs` prints a wallet proof's shape, upload size and proving time. The stored output is for a demonstration shape with 484 lanes.
- `seal/src/bin/keccak_bench.rs` runs the batched proof of the permutation alone, on true and false traces.
- `seal/src/bin/seal_bench.rs` prints a block proof's round errors, size and times. It also tries cheating wallets and aggregators, makes cuts, and runs Vis on the query log. Like `keccak_bench`, it is set for 103 bits per round.
- `bounds.py` evaluates Theorems 1 and 2, and finds the number of positions for each parameter set of Section I. Run it with `python3 bounds.py`; its output is `bounds.out`.
- `costs.py` counts the sizes of uploads, registrations and the block proof of Section D for those sets, and estimates the aggregator's time from unit costs listed at its top. It takes about a minute, and its output is `costs.out`.
- `margins.py` computes the margins and limits that Sections A, F, G and I quote beside those figures: where TurboSHAKE's claim is applied, the price of many keys and of the quantum store, the budgets from which Theorem 2 gives nothing, and the batch sizes against a payment with two new notes. Run it with `python3 margins.py`; its output is `margins.out`.
- `timings.py` times the compiled payment in the shared crate, registration, and plain recursion with [the BLAKE3 proof](../../shared/blake3-proof/), on one core. Its first lines say what to build. It takes eight minutes and 4 GB, and its output is `timings.out`.
- `repair.py` is for the repair of a quantum prover's state after a measurement. It computes the constants of Lemma 15 and Fact N1, the two sweeps that finish the proof of Fact N2, and the constants of Lemma 19 and Theorem H1. Run it with `python3 repair.py`, which needs NumPy; its output is `repair.out`.
