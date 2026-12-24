#!/bin/sh
# Runs the Lean checkers on the 17 circuits of the sealed-cell design and on the flat authority proofs, and on circuits with one check deleted.
. "$(dirname "$0")/../../cell-design/circuit-checks/common.sh"
check=$(program systems/sealed-cell-design CircuitCheck/Run)
cell=$(program systems/cell-design CheckRun/Run)
exported sealed-cells sc-check sealed15 mutants
each $check signature -- P Au0 Au Arr J wx ws wp wm wc wa dr da dn rel top seal > "$here/circuits.out"
each $cell -- signature >> "$here/circuits.out"
each $check signature -- $(mutants) | tally > "$here/deleted.out"; done_with
exported sealed-cells sc-check sealed24
{ echo "block trees of depth 24:"; each $check signature -- P; } >> "$here/circuits.out"; done_with
exported sealed-cells sc-check flat mutants
each $check signature -- A4 A8 A16 > "$here/flat.out"
each $check signature -- $(mutants) | tally > "$here/flat-deleted.out"; done_with
