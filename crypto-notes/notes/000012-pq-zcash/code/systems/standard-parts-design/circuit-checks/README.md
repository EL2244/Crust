# Runs of the circuit checkers of the standard-parts design

`sh run.sh` applies [the checkers of the sealed-cell design](../../sealed-cell-design/circuit-checks/README.md) to the value proof P, the authority proof A and the twelve circuits of the tower of [the standard-parts design](../../../../notes/systems/standard-parts-design.md), with output in `circuits.out`. `deleted.out` is for P and A built with one named check left out. The checkers read the constraints outside the region of A, and none inside it.
