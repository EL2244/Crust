# The wide prover and its round errors

These programs go with [the page on the wide prover](../../../notes/short-proofs/wide-aggregation-level.md).

## Round errors

`round_budget.py` evaluates Theorem W in exact arithmetic. It prints each round's error in bits, for one proof without hiding, over a field of 192 bits.

Run `python3 round_budget.py [shape ...]`. A shape is `nb,rows,lanes,nfin` followed by `k,d,t,g` for each level, and it is wide if the first `k` is 7.

`round_budget.out` is the output with no arguments. It covers the wide merge shape, a narrow shape for comparison and the down shape, each sized for 132 bits and then for 128. Every shape gets two lines. The `closed-form` line uses the correlated-agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and is the one that the page quotes. The `searched` line optimizes the integer parameters behind that bound, which improves only the folding rounds. The last lines give the effect of halving the thresholds' parameter $M$, the cap that 64-bit keys put on step W0, and the numbers of queries at which the bounds of Section 3 reach 1, for one proof and for a tree.

## Prover and verifier

The Cargo workspace implements steps W0 to W6 on the keyed hash calls and three-child Merkle trees of [the base proof system](../../shared/blake3-proof), and merges wallet proofs of [the registry design](../../systems/registry-specification).

| Crate | What it holds |
|-|-|
| `prover` | The verifier, which runs directly or as a circuit, for narrow, hiding and wide shapes, and a prover for the shapes that do not hide. `wide.rs` has the carry block and steps W0 to W5, and `c/wide.c` has the byte kernels of Section 4. Fields, hash calls, the narrow block and the trees come from the base system |
| `base` | The base system's gadgets, built against this prover |
| `merge` | The merge circuits, the accumulated claim and the tree: first and upper merges, down proof, wrap and final proof. The program `bench` times them |

The kernels and the wide rounds have the same form as in [the prototype of the cell design](../../shared/cell-prototype), which uses them with BLAKE3's standard interface, binary trees and blocks of 106 rows. Wallet proofs are made by the registry design's own prover.

The code needs clang, binutils, and AVX-512 with VBMI2, GFNI and VPCLMULQDQ.

    export RUSTFLAGS="-C target-cpu=native"
    cargo test --release    # about three minutes
    sh run.sh               # the figures of Section 5, as in bench.out
    python3 estimates.py    # reads bench.out, prints estimates.out

`bench.out` has six runs of each tree on one core of a Xeon Platinum 8375C, with sizes before the bar on each line and times after it. A proof with three-child trees varies in length by a few hundred bytes, since some nodes have only two children. The final proof uses binary trees and has a fixed length. The count of calls for a verifier leaves out the 24 that hash the child's statement and accumulated claim. A check includes the accumulated claim, which reads the matrices of all 24 circuits in the registry (23 in the tree with first merges of 16, which has no down proof). The memory is what the first merge adds to the process.

`estimates.py` collects the ranges over the runs, and computes how many verifiers fit in one proof, here and in [the batch prover](../../recursion/verifier-trace-batch-prover), the ratios between the columns, and the bytes that a wide merge moves to and from memory.

## Tests

- `prover/tests/narrow.rs`: on narrow shapes the circuits and the proofs equal those of the base system, word for word, and its hiding proofs verify here.
- `prover/tests/wide.rs`: every case of Lemma W1, the carry block against BLAKE3, proofs against those of a slow prover written from the verifier, and a flipped bit in each word of a proof and across the trace. For the check of step W5, the last check, the roots, the grinding and the two kinds of hint, a false proof is refused by that check alone. These tests build with the feature `tests`, which lets them delete a check.
- `merge/tests/tower.rs`: on small, insecure shapes, honest trees and cuts verify, while altered children, heights and accumulated claims are refused. Forgeries pass once the check on heights, on the key, on the choice of one circuit or on the fold is deleted. A proof against empty matrices is caught only by the last check of the accumulated claim.
- `merge/tests/free_words.rs`: in the full-size circuits, the only words that the constraints do not derive are proof words and the intended hints.

## Where it stops

The registry here has the twelve wallet circuits and those that lead to a block proof, without the design's proofs over past blocks. The prover has no portable path.

`sh pinned.sh` measures the pinned form of Section 6 with [the cell prototype's prover](../../shared/cell-prototype/prover) in the keyed-data mode, on stand-in wallet proofs; the output is in `pinned.out`.
