#!/bin/sh
# Rewrites the .out files. The wallet proofs of the sample payments are kept in $PAYMENTS (about 0.3 GB).
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" PAYMENTS="${PAYMENTS:-$(mktemp -d)}"
F=$(mktemp -u) || exit; trap '[ ! -e $F ] || { rm "$F"; exit 1; }' EXIT      # the exit status is 1 if a program or a test fails
r() { (cd ../../../shared/sealed-cells && cargo run -q --release -p sc-tower --bin "$@" 2>/dev/null) || touch $F; }
{ r tower_counts; echo "d = 24"; r tower_counts deep | grep -E ' (P|wx|ws|wp|dr):'; } > counts.out
r tower_plans > plans.out
(cd ../../../shared/sealed-cells && cargo test -q --release -p sc-tower --test tower --test real --test wires -- --nocapture --test-threads 1 2>/dev/null || touch $F) |
    grep -oE '> .*|test result.*' | sed 's/; finished.*//' > tests.out
r bench_tower sealed 1536 512 0 > /dev/null; r bench_joined 512 0 > /dev/null; r bench_single 512 0 > /dev/null   # make the wallet proofs on all cores
export RAYON_NUM_THREADS=1
{ grep -m1 'model name' /proc/cpuinfo; r bench_tower sealed 1536 512 3; echo "joined variant"; r bench_joined 512 5; echo "single-proof variant"; r bench_single 512 5; } > bench.out
