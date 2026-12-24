#!/bin/sh
# Proves every step of the toy chain on one core, with each shape for the builders' circuits, and prints the time of a step by circuit.
# About 15 minutes. For a core without GFNI, set RUSTFLAGS="-C target-cpu=skylake-avx512".
cd "$(dirname "$0")"
cargo build -q --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/prime-builder
grep -m1 "model name" /proc/cpuinfo
echo "## own shape"; $B chain proofs | grep '^#'
echo "## large shape"; INDEX=large $B chain proofs | grep '^#'
