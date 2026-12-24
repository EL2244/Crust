#!/bin/sh
# Rewrites the .out files. times.out is for one core.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
F=$(mktemp -u) || exit; trap '[ ! -e $F ] || { rm "$F"; exit 1; }' EXIT      # the exit status is 1 if a program or a test fails
r() { b=$1; shift; cargo run -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-proof-tests --bin $b -- "$@" 2>/dev/null || touch $F; }
for t in verifier arithmetization hiding startup; do r proof_tests $t > $t.out; done
RAYON_NUM_THREADS=1 r proof_times > times.out
