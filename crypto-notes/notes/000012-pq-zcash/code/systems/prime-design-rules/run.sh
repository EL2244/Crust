#!/bin/sh
# Builds the crate, runs its tests and writes the .out files. "sh run.sh real" adds the runs with real proofs,
# "sh run.sh large" real proofs of payments of up to 4,095 actions, and "sh run.sh lean" the Lean validator.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RUST_MIN_STACK=67108864
(cd ledger && cargo build --release --locked)
B=${CARGO_TARGET_DIR:-ledger/target}/release
$B/vectors > vectors.out
$B/bytes > bytes.out
$B/attacks > attacks.out
$B/steps > steps.out 2> /dev/null
(cd ledger && cargo test --release --locked)
python3 digests.py
python3 compare.py
machine() { grep -m1 "model name" /proc/cpuinfo; grep -q gfni /proc/cpuinfo && echo "one core, with GFNI" || echo "one core, without GFNI"; }
if [ "$1" = real ]; then
    machine > real-times.out
    $B/real > real.out 2>> real-times.out
    $B/attacks real | cmp - attacks.out
fi
if [ "$1" = lean ]; then
    W=$(mktemp -d)
    $B/lean-vectors | MAIN=ExecutableRuns/LedgerVectors sh ../../../lean/systems/prime-lean-checks/tools/check-files.sh $W > lean.out
    rm -r "$W"
fi
if [ "$1" = large ]; then
    machine > steps-times.out
    $B/steps real 2>> steps-times.out | cmp - steps.out
fi
