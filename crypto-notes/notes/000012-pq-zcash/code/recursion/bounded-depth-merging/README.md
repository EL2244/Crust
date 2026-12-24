# Code for merging at bounded depth

These programs go with [Bounding the depth of recursion limits what strangers can merge](../../../notes/recursion/bounded-depth-merging.md). Each `NAME.out` is the output of the program or mode of that name.

## The rank rule

Run each script with `python3 NAME.py`. They work with ranks and lists, and make no proofs.

- `rank_tests.py` tests the Kraft test (Lemma 3), the bands and moves (Lemmas 4(b) and 5) and the count of kept proofs (Proposition A), by exhaustive search and on random cases.
- `merge_counts.py` counts the pairs of list lengths that cannot merge, and the generations that Corollary 2 calls for.
- `merge_cases.py` tries the eleven scenarios of the appendix.
- `bounds.py` evaluates the bounds of sections 5 and 7: privacy over many releases, the query counts at which Theorem 9 and Lemma 10 reach 1/2, and the time to decode.
- `rank_figure.py` draws the figure of bands and ranks. It needs matplotlib.

## The prototype

`build/` proves and checks objects of all seven circuits, on the test ledger of the recursive design. It needs Rust, clang, g++ and AVX-512 with VPCLMULQDQ and GFNI.

- `build/prover` is the IOP over GF(2^192) for BLAKE3 circuits. It has the tags in the hash counter, the masks, the deferred matrix claims and the decoder (`decode.rs`). `bits SHAPE` prints the counts for a parameter set.
- `build/nodes` has the registry, headers, rank rules, padded fold and simulation trapdoor (`recursion.rs`), the witnesses of `finish`, `gather` and `walk` (`witness.rs`), and first releases, moves, closes and Check (`host.rs`).

The application constraints are not written in Rust. [A Lean program](../../../lean/recursion/bounded-depth-merging/tools/) prints the statements that the mechanical check looks for, and they are stored in `parts.tar.xz`. The compiler for them, the ledger, the signer and the history proof come from [the recursive design's code](../../shared/recursive-proof/).

In `build`, `sh run.sh DIR` unpacks the statements into `DIR` and writes all outputs but the times, in roughly an hour of core time. `circuit_files` writes the circuits into `DIR` for Lean's check, whose results are in `lean.out`, and `planner` prints the least rank at which its search forms a block from single stamps. The main program, `capped_merge`, has these modes.

| Mode | What it does |
|-|-|
| `sizes` | Proves and checks an object of each id, and prints its size. |
| `rules` | Breaks each rank rule and some of the ledger's rules on purpose, forges roots and accumulators, and offers Check good proofs for lists that it must refuse. It is run again without each of ten checks, to see which forgeries then pass. |
| `edges` | Runs the edge cases of Lemmas 4 and 5. Its long lists are stamps for random words, made through the simulation trapdoor. |
| `complete` | Counts the constraints that read the mask zone, and proves random steps over children of random ids, ranks and anchors. |
| `block` | Closes a block from first releases. On several cores it also merges its halves as stamps, then cuts and closes. |
| `chain` | Writes a chain with six block proofs into `DIR`, for Lean's validator. |
| `views` | Gives two different inputs the same view by solving for pads and masks. To make that possible, it leaves the pads' commitment out of the fold. As controls, it leaves one group of masks unsolved, or all, and the views differ. |
| `decode` | Runs the decoder on honest logs with noise on the unopened leaves. In the worst case tried, sqrt(n(k-1)) points of the first oracle are left intact. |
| `times` | Times the jobs in the page's table. `times.sh` runs it on one core, with `block 75` and with `recursive_times`, which does the same jobs in the recursive design. |

A time covers the witnesses, the history proof and each proof with the prover's own check of it, but not the signer.

Wallets' keys and notes come from fixed seeds. The masks are expanded from a seed, which comes from the operating system except in `rules`, `views` and `decode`. All modes but `block`, `chain` and `times` need the test hooks, which change the key. The hook `PLANT` replaces the simulation trapdoor's public constant by one with a known preimage, and `DELETE` names checks to drop. The coset counts in `decode.out` move slightly from one compilation to the next.

The "shape count" in `sizes.out` is the number of bits in the weakest round, in the ideal model. It picks the first oracle's best threshold from a short grid, so it can exceed the page's 132 (the final shape gets 132.7). The decoder finds errors on one fixed sum of codewords, and counts its products by formula. The prover also has a front end for wide (128-row) shapes, whose bit matrices are part of the folded vector; the three shapes here are narrow.
