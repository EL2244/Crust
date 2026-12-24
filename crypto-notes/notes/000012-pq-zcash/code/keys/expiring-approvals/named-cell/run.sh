#!/bin/sh
# Rewrites counts.out and tests.out. "sh run.sh time" prints medians of 41 paired runs on one core.
cd "$(dirname "$0")" || exit
export RUSTFLAGS="-C target-cpu=native"
if [ "$1" = time ]; then RAYON_NUM_THREADS=1 exec cargo run -q --release --bin counts time 41 2>/dev/null; fi
cargo run -q --release --bin counts 2>/dev/null > counts.out || exit 1
t() { o=$(cargo test -q --release --test rules -- --nocapture --test-threads 1 $1 2>/dev/null) || fail=1; printf '%s\n' "$o" | grep -E ': ' | sed 's/; finished in.*//'; }
{ echo "relation checked natively"; t; echo "real signatures and proofs"; PROOFS=real t attacks; PROOFS=real t windows; } > tests.out
exit ${fail:-0}
