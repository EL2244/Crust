# Code for the short block proof

These programs go with [the short block proof](../../../notes/short-proofs/short-block-proof.md), a batch proof whose committed data can be read from the log of oracle queries, and from which transactions can be cut. Each cell of a transaction fills one slot of the batch.

## Calculations

Each script runs with `python3`, and its output is in the `.out` file beside it. `shapes.py` is the common module: for a target and a batch size, it finds the opening and the keel with the fewest bytes.

- `keel_sizes.py` prints the calls of a package, the size of the keel's messages, and the shapes that the prover uses.
- `bound.py` evaluates Theorem S for the 128-bit shapes, at several values of $T_1$, and the collision finder's time. A tree with $n_j$ leaves, of which $w_j$ are opened, counts $m_j=4\sqrt{n_j}+4w_j+4$.
- `counts.py` counts the slot-local rounds, the calls of the outer table, the size of an open batch proof and the bytes of a layer.

## Prover, verifier and reader

`prover/` is in C and C++, and needs AVX-512, GFNI, VPCLMULQDQ and the SHA instructions. It takes the inner commitment and the outer proof from `code/short-proofs/short-batch-proof`, the layers and the transcript from `code/shared/keccak-batch` (both with `-DSBP`), and the row proof from `code/recursion/oracle-free-merging`.

`sh prover/run.sh DIR` builds and runs everything in DIR, in about 20 minutes; `prover/run.out` holds its output. `sh prover/run.sh DIR times` then makes the timed runs of `prover/times.out`.

| File | Role |
|-|-|
| `cell.h`, `wallets.cpp` | The cell relation of [the ledger](../../../notes/systems/end-to-end-theorem.md) in 84 calls, its proof and the key proof at three parameter sets, and a generator of versions |
| `package.cpp` | A cell's three proofs and its ties in row form (Section B.2) |
| `front.c`, `cut.c`, `whole.c` | The front ends with cuts (Section A.2) and without (Section B.2) |
| `keel.c` | The keel (Section A.1), and the rest of the proof |
| `read_outer.c`, `reader.c`, `decode.c` | The reader: the outer table from the log, then the keel's levels, decoded from errors and erasures |
| `block.c` | Admits the cells of a file, proves, verifies and cuts |
| `test_*.c` | Flipped bits, false messages, false cells and withheld queries. Forgeries are refused, and pass once the check against them is left out |
| `sets.sh`, `shapes.h`, `layout.c` | Parameters for round errors of $2^{-106}$, $2^{-118}$ and $2^{-128}$, at 64 and 1,024 slots |

In `run.out`, a test prints how many trials were accepted out of how many, and "law" is the number that we predict. The runs with a law shrink one parameter so that it can be tested: one position for each level of the keel, or one slot-local challenge drawn from 128 values. `test_forgeries.c` also counts the bytes of a slot: each is a byte of the body, or a constraint fixes it. Times are for one core, count admission, and take grinding at its mean.

The wallets' keys and randomness come from a seed, and the block prover's fresh bytes are constants, so that runs repeat.

## Choices that the page leaves open

- The last word of the keel packs four entries of a row in an element of $K$, so $\lambda$ has one free coordinate for four columns. The error of $v$ is still $2/\vert K\vert$.
- A proof's top string holds its ports and both children of each stratum's root. A column holds its position. The cell proof has 576 rows and 598 glue equations.
- With cuts, one slot-local sumcheck covers the products of all three proofs, and one covers their weighted entries.
- All inner nodes under $h$ share a domain byte, as do all hidden words and the two tops of the opening.
- The verifier takes the records as given. It tests that the cells of a version are adjacent and agree on its signature hash, fee, value, height and length.
- The opening has two levels, so batches have at most 1,024 slots. The prover aborts on a refused challenge. The real slots hold cells, and every batch proof is in closed form (Section A.3).
