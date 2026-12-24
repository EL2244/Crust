# Code for feed-forward notes

The sizes and error terms reported in [feed-forward notes](../../../notes/systems/feed-forward-notes.md) are produced by the scripts in this folder. `table_pass.c` measures the time of the pass over the table for one transaction, and `batch/` contains a prototype of the batch ledger. Every timing was measured on an Intel Xeon Platinum 8488C.

## Scripts

Run a script as `python3 NAME.py`. Its output is stored in `NAME.out`.

- `parameters.py` lists the parameter sets of Section I, with their error terms and unsigned sizes, for the single transaction, the batch slot and the static store, and the supply bounds after a table of honest payments. Its count of the allowed challenges of a seed tree is exact.
- `totals.py` adds signatures, nonces, hints and the parts shared by a batch to these sizes. It then scales the measured passes to 2^32 rows and works out the growth of the ledger. Its inputs are `batch/sizes.out` and the two files of times.
- `reopen.py` computes the work that an observer needs to open one of our seed trees, once its owner has opened it twice.

## The pass over the table

Working in GF(2^160), `table_pass.c` evaluates the table's terms for two inputs of a private cycle, the same terms over a sketch, and the folds of a shared cycle, on a table of pseudorandom rows. It first compares them with bitwise arithmetic. It calls for AVX-512 with VPCLMULQDQ, and for 5.1 GB of memory. The first line of `table_pass_times.out` states which processor was used.

    cc -O3 -march=native table_pass.c -o table_pass
    sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1 > table_pass_times.out
    ./table_pass > table_pass.out 2>> table_pass_times.out

## The prototype

`batch/` implements Sections F.1 and F.2 of the page under [profile P1](../../../conventions.md#security-bounds), together with the seeded variant and the lone postings of Section H. The code is in Rust. It includes `code/shared/blake3-lanes/compress.rs`, is linked against OpenSSL 3.5 for SLH-DSA and requires AVX-512. It does not run in constant time, and it draws all its randomness from fixed seeds, the signing keys and the secrets of the sketches included. Every slot has two inputs and two outputs, so no hash reads the arity. `sh run.sh` produces three files in roughly 20 minutes, using 6 GB of memory.

- `tests.out` contains a small ledger, single-bit changes to postings, attacks, the refusals of the ledger and the wallet, the fields that each hash reads, and the ranks of a session's view. PASS marks a test that went as expected, which for an attack means that it was rejected. A line that lists a check as switched off reports a rerun of the attack with that check disabled, and in that rerun the attack must succeed. The program exits with status 1 if a test fails.
- `sizes.out` gives the byte counts of full batches in the shapes for 2^26 and for 2^32 rows, both over a table of 2^26 synthetic rows.
- `batch_times.out` records the timings of those same runs. The validator is always single-threaded, and each of its times is the median of five runs. For the aggregator, the figures are core-seconds measured in the single-threaded runs.

| File | What it holds |
| --- | --- |
| `oracle.rs` | The oracles of Section A, with the layout of each type, and binary trees |
| `seed_tree.rs`, `note.rs` | Seed trees, families, invoices, the credit rule and recovery from a seed |
| `relation.rs` | The statement, the link of step 3, the constraints and the three algebraic checks |
| `transcript.rs` | The chain of states, and its replay from bytes |
| `wallet.rs`, `aggregator.rs`, `validator.rs` | The three parties, and the ledger |
| `sigma.rs` | The argument of the compressed form, from Section E of [the gray-box pool](../../../notes/systems/gray-box-pool-supply.md) |
| `table.rs` | The table, its folds, the tree over its rows and sketches |
