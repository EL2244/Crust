#!/bin/sh
# run.sh DIR: lays out the circuits in DIR, and writes the outputs that need neither Lean nor a quiet machine
set -e
[ $# = 1 ] || { echo "usage: run.sh DIR" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); export RUSTFLAGS="-C target-cpu=native"
sh "$here/../../../shared/recursive-proof/circuits.sh" seeded "$1/baseline" > /dev/null
o=$(sh "$here/circuits.sh" "$1/ours"); printf '%s\n' "$o" | sort -n > "$here/circuits.out"
for x in orders properties cheats; do "$here/target/release/$x" "$1/ours" > "$here/$x.out"; done
