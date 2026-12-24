#!/bin/sh
# Rewrites the saved outputs. The argument times also rewrites the times.
export RUSTFLAGS="-C target-cpu=native"
python3 bits.py > bits.out
python3 rounds.py > rounds.out
cargo run -q --release --bin sizes > sizes.out
cargo test -q --release 2>&1 | grep "test result" | grep -v " 0 passed" | sed 's/; finished.*//' > tests.out
if [ "$1" = times ]; then
    { grep -m1 "model name" /proc/cpuinfo | sed 's/.*: //; s/$/, one core/'
      RAYON_NUM_THREADS=1 cargo run -q --release --bin times; } > proof_times.out
    export RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1 RUST_MIN_STACK=268435456
    ulimit -s unlimited
    { head -1 proof_times.out
      for p in P PK; do cargo run -q --release --bin seals 3 0.2 $p; done
      for a in AK-S2 AK-S4 AK-F2 AK-F4; do cargo run -q --release --bin seals 3 0.2 PK $a; done; } > seal_times.out
fi
