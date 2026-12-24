#!/bin/bash
# allocator.sh [x86_64|aarch64]: allocator.rs on the crate, as out/ARCH/0..7/padded.so, and on a copy whose blocks have
# no unused ends, as bare.so. CC names the C compiler for ARCH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct
arch=${1:-$(uname -m)}; target=$arch-unknown-linux-gnu; out=$here/out/$arch; crate=$out/allocator
cpu=x86-64-v3; [ $arch = aarch64 ] && cpu=neoverse-n1
export RUSTFLAGS="-Ctarget-cpu=$cpu --cap-lints allow" CARGO_TARGET_DIR=$here/out/target
rm -rf "${crate:?}"; mkdir -p "$crate"; cp -r "$here"/../../code/{Cargo.toml,Cargo.lock,src} "$crate"
mkdir -p "$crate"/src/frodo/buf/allocator; cp "$here"/allocator.rs "$crate"/src/frodo/buf/allocator/mod.rs; cp "$kit"/ct.rs "$crate"/src/frodo/buf/allocator
echo 'mod allocator;' >> "$crate"/src/frodo/buf.rs
for name in padded bare; do
    cargo rustc -q --locked --release --target $target --lib --crate-type staticlib --manifest-path "$crate"/Cargo.toml
    bash "$kit"/link.sh "$out" $name "$CARGO_TARGET_DIR"/$target/release/libfastfrodo.a
    sed -i -E 's/^(const (HEAD|TAIL): usize) = .*/\1 = 0;/' "$crate"/src/frodo/buf.rs
done
