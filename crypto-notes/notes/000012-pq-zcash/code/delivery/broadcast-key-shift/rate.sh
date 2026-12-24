#!/bin/sh
# Times the note's hiding prover for BLAKE3 on one core: its main shape, and a shape for 25,535 calls.
set -e
cd ../../shared/blake3-proof
RUSTFLAGS="-C target-cpu=native" cargo build -q --release -p prover
grep -m1 'model name' /proc/cpuinfo
for s in 11,49,1,1,8,0,512,6,12,48,18,4,12,28,19 15,49,1,1,8,0,400,6,14,64,22,4,12,54,18,4,10,35,15; do
  echo "leaf $s"
  RAYON_NUM_THREADS=1 target/release/leaf $s 2>/dev/null | grep '^bits' | sed 's/ verifier .*//'
done
