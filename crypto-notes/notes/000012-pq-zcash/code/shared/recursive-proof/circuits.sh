#!/bin/sh
# circuits.sh VARIANT DIR: lays out the sixteen circuits of seeded, johnson, cube-root or unique in DIR
set -e
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; rm -f "$2/setting" "$2/shorter"
xz -dc "$here/parts.tar.xz" | tar -x -C "$2"   # the parts of seeded, and in folders those that differ
[ ! -d "$2/$1" ] || mv "$2/$1"/p.* "$2"
rm -rf "${2:?}/cube-root" "${2:?}/unique"
(cd "$here" && cargo build -q --release) || exit 1   # from its own folder, so that .cargo/config.toml applies
[ -x "$here/target/release/lay" ] || { echo "lay was not built" >&2; exit 1; }
"$here/target/release/lay" setting $1 "$2"
"$here/target/release/lay" "$2"
