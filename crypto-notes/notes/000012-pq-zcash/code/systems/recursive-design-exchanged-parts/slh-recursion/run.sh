#!/bin/sh
# run.sh VARIANT [DIR]: lays out the eighteen circuits of seeded (81 kB) or cube-root (128 kB) in DIR, and runs the tests
set -e
here=$(cd "$(dirname "$0")" && pwd); shared=$here/../../../shared/recursive-proof; dir=${2:-$here/work/$1}
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
mkdir -p "$dir"; xz -dc "$shared/parts.tar.xz" | tar -x -C "$dir"
[ ! -d "$dir/$1" ] || mv "$dir/$1"/p.* "$dir"
rm -rf "${dir:?}/cube-root" "${dir:?}/unique"; echo $1 > "$dir/variant"
xz -dc "$here/parts.tar.xz" | tar -x -C "$dir"   # the relations of null, sgx and rl without signature checks
cargo build -q --release --manifest-path "$here/Cargo.toml"
"$here/target/release/lay" "$dir"
for x in faults "fit 200" "chain 70"; do "$here/target/release/run" "$dir" $x; done
