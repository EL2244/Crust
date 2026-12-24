#!/bin/sh
# run.sh DIR [TEST..]: lays out the circuits in DIR if they are not there, and writes TEST.out for each test
set -e
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
here=$(cd "$(dirname "$0")" && pwd); dir=$1; shift
[ -f "$dir/key" ] || sh "$here/../../../shared/recursive-proof/circuits.sh" seeded "$dir" > /dev/null
cargo build -q --release --manifest-path "$here/Cargo.toml"
for t in ${*:-view tables seeds branch}; do
  "${CARGO_TARGET_DIR:-$here/target}/release/hiding-tests" $t "$dir" "$dir/planted" > "$here/$t.out"
done
