# Runs of the circuit checkers of the sealed-cell design

`sh run.sh` exports the constraint matrices of [the prototype](../../../shared/sealed-cells/) and applies [the checkers proved sound in Lean](../../../../lean/systems/sealed-cell-design/CircuitCheck/) to them. [The cell design's runs](../../cell-design/circuit-checks/README.md) say what it needs and how rows are counted.

`circuits.out` covers the 17 circuits of [A.3](../../../../notes/systems/sealed-cell-design.md#a3-facts-and-the-circuits-that-prove-them), the hashing of the signature check, and the value proof P for block trees of depth 24. `flat.out` covers A4, A8 and A16 of [the flat authority proof](../../../../notes/signing/flat-authority-proof.md). `deleted.out` and `flat-deleted.out` are for circuits built with one named check left out.

`sh lean-data.sh` exports the circuits on which [the kernel runs the checkers](../../../../lean/systems/sealed-cell-design/README.md#checks-run-in-the-kernel), including those of the cell and standard-parts designs, and compares them with the Lean data (`lean-data.out`). It does the same for an honest assignment for P, which `lean_assignment.py` prints as Lean data.

Each signature check is compared with an export of the same code, and the cell design's checker reads the hashing from that export.
