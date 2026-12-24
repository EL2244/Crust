# Runs of the circuit checkers of the cell design

`sh run.sh` exports the constraint matrices of [the prototype](../../../shared/cell-prototype/) and of [the base prover](../../../shared/blake3-proof/), and applies [the checkers proved sound in Lean](../../../../lean/systems/cell-design/README.md) to them as compiled programs. It needs cargo, the set-up of [the Lean folder](../../../../lean/README.md), 10 GB of memory and 4 GB in `TMPDIR`.

| Output | Circuits |
|-|-|
| `standard.out` | The matrices of one hash call, the signature check, both cells, clearing, the ten merge circuits and the three update circuits, in the standard mode |
| `keyed.out` | The same in the keyed-data mode, without the first two |
| `base-merges.out` | The merge circuits of the base prover |
| `*-deleted.out` | Circuits built with one named check left out, which a checker should refuse |

A *constraint* is a row of the matrices over the extension field. Rows whose left factors are single words split into three rows over words, and a line says how many of the distinct rows the checker looked up. The checker for the signature's hashing does not read its algebra, so it accepts the three deletions there. The checker for a cell compares it with the intact signature check, and so refuses them.

`lean_data.py` prints an exported circuit as Lean data, for [the checks that the kernel runs](../../sealed-cell-design/circuit-checks/README.md). `sh lean-data.sh` re-exports the circuits of the keyed-data mode and compares them with [their Lean data](../../../../lean/systems/cell-design/keyed-data/README.md) (`lean-data.out`).

`sh assignments.sh` tests honest assignments against the constraints as Lean reads them, with output in `assignments.out`.
