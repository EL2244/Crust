#!/bin/sh
# run.sh DIR: lays out the circuits under DIR, and writes circuits.out, flows.out, attacks.out and times.out
set -e
: "${1:?usage: run.sh DIR}"
here=$(cd "$(dirname "$0")" && pwd); shared=$here/../../../shared/recursive-proof; bin=${CARGO_TARGET_DIR:-$here/target}/release
export RUSTFLAGS="-C target-cpu=native"
(cd "$here" && cargo build -q --release)
(unset CARGO_TARGET_DIR; sh "$shared/circuits.sh" seeded "$1/base" > /dev/null)
for d in twice narrow; do mkdir -p "$1/$d"; cp "$1"/base/p.* "$1/$d"; done
"$bin/lay" "$1/twice" > "$here/circuits.out"
"$bin/flows" "$1/twice" > "$here/flows.out"
"$bin/attacks" "$1/narrow" > "$here/attacks.out"
"$bin/times" "$1/base" "$1/twice" > "$here/times.out"
