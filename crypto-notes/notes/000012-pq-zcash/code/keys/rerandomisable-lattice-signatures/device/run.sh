#!/bin/sh
# PROCS sets the number of processes. With 4, the three take about 2, 5 and 20 minutes.
cd "$(dirname "$0")"; python3 kernels.py || exit 1; cargo build -q --release --manifest-path ../../../shared/shifted-keys/Cargo.toml
python3 test.py > test.out
python3 measure.py 1000 > measure.out
python3 fault_runs.py 1 > fault_runs.out
