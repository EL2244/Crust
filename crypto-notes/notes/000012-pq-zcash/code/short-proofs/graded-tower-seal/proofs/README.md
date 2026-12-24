# The graded tower's files and proofs

These scripts make the circuit file of [the graded tower](../../../../notes/short-proofs/graded-tower-seal.md), run Lean's check on it, prove payments and blocks, and measure them. The programs are those of the short tower, at other parameters: [the wallet proofs and the batch](../../../shared/wallet-proof/), [the block proof](../../short-tower-block/), [the ledger and the circuits](../../../systems/tower-specification/), and [the compiler and the drivers for Lean](../../../systems/proof-tower-machine-checks/). They also make the wallet proofs that [the seal](../../../shared/masked-seal/) takes.

`bash run.sh MATHLIB WORK` runs all the steps, and `bash run.sh MATHLIB WORK STEP ..` runs some. MATHLIB is a Lake project with Mathlib built. The provers need AVX-512 with GFNI and VPCLMULQDQ, and WORK takes about 12 GB. The environment variable `PIN`, if set, is put before each timed command, as in `PIN="taskset -c 2"`. With `LEAN_FLAGS=--skip-proofs`, the same code is compiled without checking the proofs. Keys, masks and the batches' salts come from fixed seeds.

| Step | What it does | Output |
|-|-|-|
| `lean` | Compiles `lean/Graded.lean`, with its module `GradedParts.lean`, and the drivers' [`Verify.lean`](../../../systems/proof-tower-machine-checks/Verify.lean) over [the recursive ledger's folder](../../../../lean/shared/recursive-ledger/) | |
| `files` | Derives the circuit files from `graded.txt` and the circuits (`files.sh`) | `files.out` |
| `levels` | Chooses the columns of the block proof's 24 levels (`top_levels.py`), and computes their bits | `levels.out` |
| `sizes` | Counts the terms of the programs, which [the supplement on graded towers](../../../../notes/recursion/graded-proof-towers-proofs.md) caps | `sizes.out` |
| `test` | Runs `relSpread` and `okZ`, part by part and whole, against the compiler's digest | `test.out` |
| `faults` | Plants one fault at a time in the file, and lists the parts that refuse it (`faults.py`) | `faults.out` |
| `proofs` | Proves 8,192 payments for the tower and for the seal, 6,144 for the short tower, and the batches (`proofs.sh`) | `proofs.out` |
| `cheats` | Altered proofs and statements, and cheating provers, among them false anchors and indices above their bounds. Lean's verifier judges the same bytes | `cheats.out` |
| `quorums` | Payments under the spread rule | `quorums.out` |
| `wallet` | One-core times of a wallet and of admission | `wallet.out` |
| `costs` | Bytes, times and memory of the block prover, on one core and on eight (`costs.py`). Lists have no bounds and repeat after 6,144 groups, and batches of one size are timed once | `costs1.out`, `costs8.out` |

Two switches select the graded forms. The ledger's cargo feature `graded` selects a history proof with room for 16,384 entries, the wide signer and the spread rule. `BOUND=1` makes the compiler of the block proof's program add the bounds on anchors. A statement whose anchors are followed by 16 bits for each group and a word of ones has those bounds (`bounds.py`), and any other is bounded by its last anchor.

`lean/GradedCircuits.lean` writes and tests single circuits of this tower, for [the folder of circuits](../../../systems/tower-specification/circuits/).
