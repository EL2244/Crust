#!/bin/sh
# Times, sizes and peak memory of each circuit of shapes.sh on one thread: medians of 9 steps on seeded randomness, then on true randomness for the two main shapes.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 REPS=9
cargo build -q --release || exit 1
grep -m1 'model name' /proc/cpuinfo
run() { echo "## $1"; shift; target/release/reprove "$@" 2>/dev/null | sed -n -E -e 's/; check .*//' -e '/inputs|coins|memory/p'; }
leaf() { echo "## $1"; target/release/leaf $2 2>target/laps | sed -E -e 's/ verifier .*//'; echo "commitment $(grep -o 'commit0 [0-9.]*' target/laps | cut -d' ' -f2 | sort -n | sed -n 11p) ms"; rm target/laps; }
. ./shapes.sh
TRUE=1 run "two slots, true randomness drawn before the step" 1:2:1:0:20:$TWO
TRUE=1 run "one slot, true randomness drawn before the step" 1:1:1:0:20:$WRAP
