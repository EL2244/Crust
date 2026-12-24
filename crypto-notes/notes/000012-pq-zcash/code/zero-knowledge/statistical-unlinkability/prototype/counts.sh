#!/bin/sh
# Security level, capacity, gate counts and object sizes of each circuit of shapes.sh, and the counts of its native check.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" REPS=1 PADS=1
cargo build -q --release || exit 1
run() { echo "## $1"; shift; target/release/reprove "$@" 2>/dev/null | sed -n -E -e 's/ nnz .*//' -e 's/ step .* ms bytes/ bytes/' -e '/^id /p'; }
leaf() { echo "## $1"; target/release/leaf $2 2>/dev/null | sed -E -e 's/ prove .* verifier/ verifier/'; }
. ./shapes.sh
