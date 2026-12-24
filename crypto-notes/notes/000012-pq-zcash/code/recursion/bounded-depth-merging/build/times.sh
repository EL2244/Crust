#!/bin/sh
# times.sh DIR RDIR: the times on one core, without the test hooks. DIR is as for run.sh, and RDIR holds the recursive design's circuits.
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1; ulimit -s 65536
{ grep -m1 'model name' /proc/cpuinfo; for a in times "block 75"; do cargo run -q --release --bin capped_merge $1 $a; done
  echo "the recursive design"; cargo run -q --release --bin recursive_times $2; } > times.out
