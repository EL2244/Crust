#!/bin/sh
# Builds everything and rewrites the .out files. PROCS sets the number of processes for the fault runs.
set -e; cd "$(dirname "$0")"; export RUSTFLAGS="-C target-cpu=native"; P=${PROCS:-4}
python3 params.py > params.out
(cd host && cargo build --release && o=$(cargo test --release -- --nocapture --test-threads 1 2>/dev/null) && printf '%s\n' "$o" | grep -vE '^(running|test result|ok$|$)' > ../tests.out)
B=${CARGO_TARGET_DIR:-$PWD/host/target}/release; export BIN=$B
{ "$B/wallet"; echo "with a longer code at the second level:"; o=$(D1=13 "$B/wallet"); printf '%s\n' "$o" | sed 1,3d; } > wallet.out
cd device; python3 measure.py > measure.out; python3 faults_gate.py 400 $P > faults_gate.out; python3 reuse.py 6 $P > reuse.out
