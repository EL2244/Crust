#!/bin/sh
# Rewrites the outputs. JOBS sets the number of processes.
set -e; cd "$(dirname "$0")"
for w in blake3-proof cell-prototype; do (cd "../../../shared/$w" && RUSTFLAGS="-C target-cpu=native" cargo build -q --release --bin one_call); done
for s in cycles wallet rules reuse stops timing wrong_trace flips; do python3 $s.py > $s.out; done
