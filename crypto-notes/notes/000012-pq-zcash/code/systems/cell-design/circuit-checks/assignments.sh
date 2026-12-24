#!/bin/sh
# Evaluates the hypotheses and conclusions of the checkers' theorems on honest assignments for five circuits.
. "$(dirname "$0")/common.sh"
run=$(program systems/cell-design CheckRun/Assignment)
assigned() { exported "$1" "$2"; (cd "$root/code/shared/$1" && cargo run -q --release -p "$2" --bin assign "$d"); }
assigned cell-prototype exclusion-proofs
each $run -- cell48 cell57 clearing wide > "$here/assignments.out"; done_with
assigned blake3-proof stamp
each $run -- node2 >> "$here/assignments.out"; done_with
