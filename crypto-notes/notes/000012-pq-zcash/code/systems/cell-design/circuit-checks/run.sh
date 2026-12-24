#!/bin/sh
# Runs the Lean checkers of the cell design on the prototype's circuits, and on circuits with one check deleted.
. "$(dirname "$0")/common.sh"
cell=$(program systems/cell-design CheckRun/Run)
update=$(program sets/static-nullifier-exclusion DigestLedgerStamps/UpdateRun)
keyed=$(program systems/cell-design/keyed-data CheckRun/KeyedRun)

exported cell-prototype exclusion-proofs
{ each $cell -- block signature cell* clearing $(ls merge* | sort -V); each $update -- update*; } > "$here/standard.out"; done_with
exported cell-prototype exclusion-proofs mutants
{ each $cell -- $(mutants | grep -v update); each $update -- $(mutants | grep update); } | tally > "$here/standard-deleted.out"; done_with

exported blake3-proof stamp mutants
each $cell -- block* node* $(ls stamp* | grep -v '\.' | sort -V) > "$here/base-merges.out"
each $cell -- $(mutants) | tally > "$here/base-merges-deleted.out"; done_with

export RUSTFLAGS="$RUSTFLAGS --cfg keyed" CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$root/code/shared/cell-prototype/target}/keyed"
exported cell-prototype exclusion-proofs
each $keyed signature -- cell* clearing $(ls merge* | sort -V) update* > "$here/keyed.out"; done_with
exported cell-prototype exclusion-proofs mutants
each $keyed signature -- $(mutants | grep -v '^signature') | tally > "$here/keyed-deleted.out"; done_with
