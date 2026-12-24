#!/bin/sh
# circuits.sh DIR [lean]: lays out the recursive design's circuits with Serve, Join and Derive in DIR, runs a chain with real proofs, and times the steps.
# With "lean", it also exports the parts again, runs the test of the circuit files, and lets Lean's validator judge the chain (about 20 GB of memory).
set -e
here=$(cd "$(dirname "$0")" && pwd); code=$here/../../shared/recursive-proof; bin=$code/target/release; mkdir -p "$1"; dir=$(cd "$1" && pwd)
xz -dc "$code/parts.tar.xz" | tar -x -C "$dir"; rm -rf "${dir:?}/cube-root" "${dir:?}/unique"
xz -dc "$here/parts.tar.xz" | tar -x -C "$dir"   # ids 2, 3 and 4
cargo build -q --release --manifest-path "$code/Cargo.toml"
"$bin/lay" setting join "$dir"
"$bin/lay" "$dir" > "$here/circuits.out"
{ grep -m1 "model name" /proc/cpuinfo; "$bin/timings" "$dir" join; } > "$here/times.out"
"$bin/join_faults" "$dir" > "$here/faults.out"
[ "$2" = lean ] || exec "$bin/chain" "$dir" 3 0
lean=$here/../../../lean; run=sets/absence-proof-merging/block-join/run; new=$(mktemp -d)
python3 "$lean/build.py" --exe $run/ExportParts.lean "$new"
for f in "$new"/*; do cmp "$f" "$dir/$(basename "$f")"; done
{ python3 "$lean/build.py" --exe $run/Check.lean "$dir"
  python3 "$lean/build.py" --exe $run/Node.lean "$dir" < /dev/null > /dev/null
  "$bin/chain" "$dir" 3 0 "$lean/_build/bin/$run/Node"; } > "$here/chain.out"
