#!/bin/sh
# Rewrites the .out files. PIN is a prefix for the timed run, such as "taskset -c 2".
set -e
cd "$(dirname "$0")"
export RUSTFLAGS='-C target-cpu=native'
cargo test --release -- --nocapture --test-threads=1 | grep -v '^running\|^test result\|^$' > tests.out
cargo run -q --release --bin bench 100 > sizes.out
for run in 1 2 3; do $PIN cargo run -q --release --bin bench 21 times; done > times.out
python3 mutants.py > mutants.out
