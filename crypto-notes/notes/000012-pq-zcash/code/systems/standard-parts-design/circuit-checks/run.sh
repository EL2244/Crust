#!/bin/sh
# Runs the Lean checkers on P, A and the tower of the standard-parts design, and on circuits with one check deleted.
. "$(dirname "$0")/../../cell-design/circuit-checks/common.sh"
check=$(program systems/sealed-cell-design CircuitCheck/Run)
exported sealed-cells sc-check standard15 mutants
each $check signature -- P A wx ws wp wm wc wa dr da dn rel top seal > "$here/circuits.out"
each $check signature -- $(mutants | grep '^[PA]\.') | tally > "$here/deleted.out"; done_with
exported sealed-cells sc-check standard24
{ echo "block trees of depth 24:"; each $check signature -- P; } >> "$here/circuits.out"; done_with
