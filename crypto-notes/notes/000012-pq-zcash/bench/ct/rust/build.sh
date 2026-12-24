#!/bin/bash
# build.sh OUT: links the adapter as OUT/@/rust-avx2.so, rust-avx512.so and rust-avx512-icelake.so.
# It builds a copy of the crates in which the Gaussian sets skip their self-test, which takes seconds in every process,
# and no operations are counted, since steptaint wants the public state of two calls to be equal.
set -e; here=$(cd "$(dirname "$0")" && pwd); root=$here/../../../../..; mkdir -p "${1:?usage: build.sh OUT}"; out=$(cd "$1" && pwd)
n=$out/rust/notes/note; mkdir -p "$n"/{code/delivery,code/systems/lattice-node-design,bench/ct} "$out/rust/tools/ct"
for d in code/shared code/delivery/lwe-diversified-addresses code/systems/lattice-node-design/slot-kem code/rust-toolchain.toml bench/ct/rust; do
    cp -ru "$here/../../../$d" "$n/$(dirname $d)"
done
cp -u "$root/tools/ct/ct.rs" "$out/rust/tools/ct"; cp -u "$n/code/rust-toolchain.toml" "$n/bench"
t=$n/code/shared/cell-prototype/delivery/src/self_test.rs
sed -i 's/^fn first_use() {.*}$/fn first_use() {}/' "$t"; grep -qx 'fn first_use() {}' "$t"
t=$n/code/shared/cell-prototype/delivery/src
sed -i -E 's/(fn (tick|tk)\([^)]*\)) \{.*\}$/\1 {}/' "$t"/{hash,table}.rs; [ $(cat "$t"/{hash,table}.rs | grep -cE 'fn (tick|tk)\([^)]*\) \{\}$') = 2 ]
sed -i 's/-fPIE/-fPIC/' "$n"/code/shared/{sealed-cells/kem,cell-prototype/prover}/build.rs # their C code goes into a shared object
echo '{ global: ct_open; local: *; };' > "$out/rust/exports"
for b in avx2:x86-64-v3 avx512:x86-64-v4 avx512-icelake:icelake-server; do
    (cd "$n/bench/ct/rust"; RUSTFLAGS="-C target-cpu=${b#*:} -A warnings" cargo build -q --locked --release --target-dir "$out/rust/${b%:*}")
    bash "$root/tools/ct/link.sh" "$out" rust-${b%:*} "$out/rust/${b%:*}/release/libadapter.a" -lpthread -ldl -lm -Wl,--version-script="$out/rust/exports"
done
