#!/bin/bash
# build.sh [x86_64|aarch64]: the two adapters, as out/ARCH/0..7/whole.so and parts.so.
# CC names the C compiler for ARCH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct
arch=${1:-$(uname -m)}; target=$arch-unknown-linux-gnu; out=$here/out/$arch
cpu=x86-64-v3; [ $arch = aarch64 ] && cpu=neoverse-n1
export RUSTFLAGS="-Ctarget-cpu=$cpu -Cdebuginfo=line-tables-only" CARGO_TARGET_DIR=$here/out/target
cargo build -q --locked --release --target $target --manifest-path $here/Cargo.toml
bash $kit/link.sh $out whole $CARGO_TARGET_DIR/$target/release/libwhole.a
rm -rf "${out:?}/crate"; mkdir -p $out/crate; cp -r $here/../../code/{Cargo.toml,Cargo.lock,src} $out/crate
mkdir $out/crate/src/frodo/parts; cp $here/parts.rs $out/crate/src/frodo/parts/mod.rs; cp $kit/ct.rs $out/crate/src/frodo/parts
printf '#[allow(missing_docs)]\nmod parts;\n' >> $out/crate/src/frodo/mod.rs
cargo rustc -q --locked --release --target $target --lib --crate-type staticlib --manifest-path $out/crate/Cargo.toml
bash $kit/link.sh $out parts $CARGO_TARGET_DIR/$target/release/libfastfrodo.a
