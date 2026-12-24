#!/bin/sh
# Rewrites times.out. PIN is a prefix for the timed runs, such as "taskset -c 2".
set -e; cd "$(dirname "$0")/host"; export RUSTFLAGS="-C target-cpu=native"
cargo build --release
for run in 1 2 3; do $PIN "${CARGO_TARGET_DIR:-target}/release/wallet" time; done > ../times.out
