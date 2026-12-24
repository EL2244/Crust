#!/bin/sh
# circuits.sh DIR: lays out the 15 circuits in DIR. The parts, as Lean exports them, go to DIR/parts.
set -e
[ $# = 1 ] || { echo "usage: circuits.sh DIR" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/parts"
xz -dc "$here/../../../shared/recursive-proof/parts.tar.xz" | tar -x -C "$1/parts" --no-recursion --wildcards 'p.*'
xz -dc "$here/parts.tar.xz" | tar -x -C "$1/parts"   # the link and the merger
rm "$1/parts/p.8" "$1/parts/p.9"
cargo build -q --release --manifest-path "$here/Cargo.toml"
"$here/target/release/lay" "$1/parts" "$1"
