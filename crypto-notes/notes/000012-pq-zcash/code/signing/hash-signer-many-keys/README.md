# Sizing a hash-based signer for a billion keys

Code for [the page of the same name](../../../notes/signing/hash-signer-many-keys.md): signers for its parameter sets, the scripts behind its figures, and small models of its proofs.

A Python file with a `.out` file beside it runs as `python3 FILE` in its own folder and prints that output. The counts need NumPy, `signer.py` needs PyCryptodome, `narrow/` needs the package blake3, and the device programs need [the Cortex-M4 emulator](../../shared/cortex-emulator). The signers are for test keys, and have no protection against side channels.

## The flat design's signer

- `format.txt` is the byte format of Appendix A, and `signer.py` signs and verifies in it.
- `checks/second.py` is a second implementation of `format.txt`, on its own sponge (`sponge.c`, written from FIPS 202). It compares itself with `signer.py` on 36 vectors.
- `checks/vectors.py` prints a test vector and the signature size for each set.
- `checks/equations.py` models the equations of Appendix B on words, and compares them with the verifier on valid and altered signatures.
- `checks/circuits.sh` runs the constraint tests of [the wallet prover](../../short-proofs/shorter-proofs-priced/payment-build) on the signers that it lays out.
- `device/signer_run.py` runs `signer.c` on the emulator, compares it with `signer.py`, and prints cycles, flash and RAM. It also flips bits of a signature. The flips that the set P0 accepts lie in the fill of chain ends, which the verifier does not read. P0's reply varies in length, and the one shown is a sample.

## The recursive design's narrow set

`narrow/narrow.py` signs and verifies, and `narrow/narrow.c` is the firmware. `run.py` compares the two on the emulator. The firmware uses the hashing code of [the wide set's firmware](../../shared/hash-tree-device).

## The figures

These are in `counts/`.

- `levels.py` evaluates the bounds, with every game at its value for a random function, except that the recursive design's PRF terms are given 165 bits (128 in the row `PRF 128`). Its columns A, M, B and Bq are the page's "one-key games", "N parameters", "random function" and "quantum". It also prints the ledger's bounds on theft and the quantum terms of Theorem 1.
- `decay.py` shows how the bounds fall beyond 2^64 messages per key.
- `faults.py` samples the cost of forging once a one-time key has signed two or three digests. It takes ideal digits and ignores the window.
- `sets.py` counts the bytes, calls and row blocks of each flat set's circuit, and `upload.py` computes the size of the wallet proof from them.
- `recursive_sets.py` counts bytes, calls and tries for the wide and narrow sets.
- `frontier_flat.py` and `frontier_recursive.py` search for good parameters. They take arguments, and `sh frontiers.sh` prints `frontiers.out`.

## Small models of the proofs

These are in `toys/`. Values have only a few bits, so that forging is easy.

- `games.py` runs a brute-force forger, sorts each forgery into the cases of Theorems 1 and 4, and plays the reductions. The count `lost` is of runs in which the forger itself found no valid signature. The last line tests that the toy verifier refuses a signature without its layers.
- `hops.py` checks that each undetectability hop of Theorem 1 joins the right two hybrids.
