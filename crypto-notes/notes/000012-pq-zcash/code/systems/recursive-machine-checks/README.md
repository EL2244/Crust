# Runs for the recursive design's machine checks

These runs go with [the page on the machine checks](../../../notes/systems/recursive-machine-checks.md). They use [the design's prover](../../shared/recursive-proof/), whose `circuits.sh VARIANT DIR` writes the circuits, and [Lean programs](../../../lean/systems/recursive-machine-checks/tools/) compiled from the model. `sh verifiers.sh seeded DIR` writes the first three files, and `cube-root` repeats two of them for the 128 kB variant. Each takes about ten minutes once Lean's part is built.

| File | What was run |
|-|-|
| `ledger.out` | The witnesses of a scenario that uses all sixteen circuits, evaluated on Lean's relations, and its blocks under Lean's rules for the shielded pool. No proofs are made, and two more epochs pass than in `chain.out` |
| `agree.out` | Our Check and Lean's, on honest objects in both forms, on altered objects and statements, and on proofs forced from false witnesses, some of them three steps below the object |
| `chain.out` | The scenario with real proofs, on a chain from genesis. Lean's validator of `rec_chainP` mines the transparent pool and judges each block. It is first offered each stamp with another fee and with another anchor |
| `instance.out`, `instance-cube-root.out` | `sh instance.sh VARIANT DIR WORK`: a shorter scenario that also uses all sixteen circuits (`instance-files`), with the provers' tables, masks and salts kept; then the test of `chain_safe` on them. They take about 40 and 50 minutes on 48 cores, with 25 and 34 GB of memory |
| `mutants.out` | [`Mutants.lean`](../../../lean/systems/recursive-machine-checks/tools/Mutants.lean) `DIR 20`: weaker proof parameters, moved entries of the bit matrices, and circuit files without one constraint. It takes about half an hour on 20 cores, with 75 GB of memory |
| `zero_weight.out` | `sh zero_weight.sh DIR`: a forger (`zero_weight.rs`) against the registry, and against a copy whose fold drops one claim; then `recAll` on the copy |
| `bounds.out` | `python3 bounds.py`: the numbers of queries at which the bounds of `Gt.good`, `step1` and `rare` reach 1/2 or 1 |

The scenario has a shielding, an exit, a payment by four signers of five, a bundle of 18 groups, merges and cuts, a spend with history, a cache with a service's facts, and 70 payments through the wide circuits, which take one step more in the cube-root variant, where `wr` joins 32 proofs. In Lean's blocks the evidence field holds a digest of the proof, which the validator fetches.
