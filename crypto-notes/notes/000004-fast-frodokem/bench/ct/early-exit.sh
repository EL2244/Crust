#!/bin/bash
# early-exit.sh [x86_64|aarch64]: builds the adapters on a copy of the crate whose comparison of ciphertexts stops at the
# first difference. The timing test has to find it: BUILT=out/early/notes/note/bench/ct/out ./time.sh planted OUT CPUS LABEL
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); note=$here/out/early/notes/note
mkdir -p "$note"/code "$note"/bench/ct; ln -sfn "$(realpath "$here"/../../../../tools)" "$note"/../../tools
cp -r "$here"/../../code/{Cargo.toml,Cargo.lock,src} "$note"/code; cp "$here"/../../rust-toolchain.toml "$note"
cp "$here"/{*.rs,Cargo.*,build.sh} "$note"/bench/ct
sed -i 's/^        acc |= load_le64(p, 8 \* l) ^ load_le64(r, 8 \* l);$/&\n        if acc \& 0x7fff_7fff_7fff_7fff != 0 { break; }/' "$note"/code/src/frodo/codec.rs
grep -q "{ break; }" "$note"/code/src/frodo/codec.rs
bash "$note"/bench/ct/build.sh "$@"
