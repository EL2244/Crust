# Non-spend over pruned epochs

Code for [Proving non-spend over pruned epochs without a proving service](../../../notes/sets/pruned-epoch-nonspend.md): the epoch trees, the child proof of absences, the value proof that verifies it, both modes of private read, and the part of a scanning wallet that builds the trees itself.

In the sources a *file* is an epoch tree, a *row* is one read, `V` is the value proof, `S` is the proof that the owner approved the payment (the *authority proof*), and the *streaming* wallet is the scanning wallet.

## Build and run

    bash build.sh         # AVX-512 with GFNI
    bash build.sh port    # AVX2
    bash tests.sh         # rewrites the .out files that hold no times

The programs go into `bin/`. They need x86-64, g++ and clang. Run the child under `ulimit -s 65536`, and set `OMP_NUM_THREADS=1` for single-core times.

## The child proof

There are two formats: 4,096 rows with a round error of 2^-140, and 16,384 rows with 2^-160, both in the ideal-cipher model.

- `child/common/` has the relation, the verifier (also written out as a circuit) and a toy chain. `child.cpp` lists the modes, one of which times the prover.
- `child/reference/` and `child/fast/` are two provers. The tests compare their proofs by length and a 32-bit checksum. The fast one also builds for SSE4 and BMI2, with `-DPORT -DW16`.
- `child/common/library.cpp` wraps the fast prover in a C function, for [the recursive design's code](../../shared/recursive-proof/inner/). The value proof below uses [the tower's wrapper](../../systems/tower-specification/circuits/history/). Built with `-DSERVICE`, the library instead proves the service proof from [the inner-proofs page](../../../notes/short-proofs/recursive-inner-proofs.md).
- `child/reference/extractor.h` recovers the table from an unordered log of oracle calls, by erasure decoding. Its output is `child/extractor.out`, and `child/decode_times.sh` times it on full tables.
- `child/child.out` has the sizes, the verifier's hash calls (the line marked `gadget` has four more, for a toy public digest) and the verdicts on planted faults. The switches `fcheat`, `pcs_cheat`, `fixw`, `quiet` and `skip` exist for these tests, and are off otherwise. A line marked "control" is meant to be accepted.
- `child/census.out` is a mechanical check of the constraints.
- `child/slice_check.py` checks on symbols that a row's adders are one BLAKE3 call, whose counter, length and flags lie off the child's reserved set for every witness.
- `round_errors.py` computes the commitment's exact round errors, and `round_errors_table.py` lists them for several shapes. `verifier_calls.py` counts the verifier's hash calls as the table grows.
- `child/times.sh` times both provers on one core, and writes `child/times.out`.

## The value proof

`value/run.sh MATHLIB WORK` compiles the circuits with [the tower's compiler](../../systems/tower-specification/circuits/), fills them from the ledger's sample payments, and proves them with [the wallet prover](../../shared/wallet-proof/). It needs Lean with Mathlib, Rust, AVX-512 with GFNI and 32 GB of memory.

- `value/proofs.out` has blocks, shapes, bytes and hash calls for `V` without history, with either child and with reads as ordinary constraints, and for the authority proof `S`. From 309 reads on the shapes are wider than Lean's verifier covers. The verifier then runs on field elements, and the file lists the degree and the ground bits of every round.
- `value/checks.out` has the verdicts of Lean's compiled tests. `TwoSizes.lean` runs those that [the theorems on two sizes](../../../lean/sets/pruned-epoch-nonspend/two-sizes/) assume. `InlineReads.lean` states `V` with reads as constraints, on trees under BLAKE3, at 33 calls a read. For the large circuits it runs the same test with a larger bound on the number of blocks. The last lines are controls, with one constraint removed.
- `value/faults.out` changes each word of a child, of its statement and of the variables that `V` holds for it. The variables that may change are 57 idle words and the two fillers of the last round. It also runs `V` on the cheating commitments of `child.out`.
- `value/tests.out` runs the wallet proof's tests on the wide shapes: cheating provers, a flipped bit in every byte and, at 309 and 1,545 reads, the masks and the decoder. At 1,545 reads the places called 31 and 32 are 47 and 48.
- `value/times.out` has proving times on one core, and memory and checking times for the wide shapes.

## Epoch trees

- `files/tree.h` defines the format. `server.cpp` serves reads, and `service.cpp` is a resident service.
- `close_epoch n dir skew` closes an epoch of `n` words by forming sorted runs and merging them once. `files/times.sh` runs both it and the scanning wallet at full size to produce `files/times.out`.
- `stream_test` tests whether streamed and in-memory records agree. `service_test.py` recomputes the records in pure Python and builds child proofs on real trees. It also emits `record_vectors.out`: four records that the Lean definition reproduces.

## Private reads

- `reads/` has the checked pass and the default two-level read of one tree, both on [the shared PIR code](../../shared/private-read/). `reads/full_size.sh` reads a full-size tree in both modes, for `reads/full_size.out`. In the last test of `reads_test.out` the server's replies are damaged on purpose, so "rows 0/8" and "ok 0" are the right result.
- `bin/server_rates` times the server's side of the checked pass, for `reads/server_rates.out`.
- `read_costs.py` models the bytes and server work of checked reads at 1, 100 and 50,000 payments per second, from the times in that file. `default_costs.py` repeats this for the default mode, at the rates fitted to real reads in [the shared model of reads](../../shared/wallet-reads/).
- `noise.py` evaluates Lemma 10, the load up to which it covers an epoch tree and the conditions of Theorem 9, and estimates how often an honest reply is rejected or missing.
- `lattice_sizes.py` prints the core-SVP block sizes of the two modes.
- `sampler_terms.py` computes the sampling and guessing terms of Theorem 9 and Lemma 14, and the depth of an epoch tree under the base block limit, for `sampler_terms.out`.

## The scanning wallet

`streaming/` builds each epoch tree from block bodies, on toy headers. `bin/wallet_test t DIR` tests it against lies, reorganizations and crashes, in a fresh subdirectory of `DIR`. Its last part needs more than 1 GB of memory. Compiling with `-DMU=1` through `-DMU=31` plants a bug; `bash streaming/planted.sh` shows that the tests catch every one (`planted.out`).

## Counts and figures

`ledger_sizes.py` derives the counts implied by the ledger constants, and `designs.py` produces the sizes of section 7 in three minutes or so. `figures.py` draws both figures on the page, and needs matplotlib.

## Limits

The code is not constant-time, and a process can run only one child prover at a time. The checked pass draws its blurring noise by rounded Box–Muller, and both modes draw secrets and errors from tables of 63-bit thresholds, where the theorems take exact discrete Gaussians. The private reads hold their tables in memory.
