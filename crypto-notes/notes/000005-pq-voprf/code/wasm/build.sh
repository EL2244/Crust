#!/bin/bash
# build.sh: writes the npm package's js/dist (scripts, client.wasm, and BUILD with the compiler and hashes) and js/test/full.wasm
# (with the server side). On x86-64 the same source gives the same client.wasm. It needs the nightly of rust-toolchain.toml, for the
# inline assembly of the constant-time barriers and for a std whose panics trap. TSC names a TypeScript compiler, such as
# "npx -y -p typescript@7.0.2 tsc". With OUT, only OUT/client.wasm is written. No wasm-opt: it can undo the constant-time masks.
set -euo pipefail
# Addresses stay below 2^31.
flags="-Ctarget-feature=+simd128 -Cstrip=symbols -Clink-arg=-zstack-size=262144 -Clink-arg=--export=__heap_base -Clink-arg=--max-memory=2147483648 -Zlocation-detail=none -Zunstable-options -Cpanic=immediate-abort"
[ "${1:-}" != flags ] || { echo "$flags"; exit; }
cd "$(dirname "$0")"; unset $(compgen -e | grep -E "^(CARGO_(BUILD|PROFILE|ENCODED|UNSTABLE|TARGET_.+_)|RUSTC)"); T=../../target/wasm
build() {
  RUSTFLAGS=$flags cargo build -q --locked --release -Zbuild-std=std,panic_abort -p sylvanite-wasm --target wasm32-unknown-unknown --target-dir $T \
    --features "$2" --config "profile.release.package.sylvanite.opt-level='s'" --config "profile.release.package.sylvanite-tokens.opt-level='s'"
  install -m644 $T/wasm32-unknown-unknown/release/sylvanite_wasm.wasm $1
}
[ -z "${OUT:-}" ] || { build $OUT/client.wasm ""; exit; }
[ -n "${TSC:-}" ] || TSC=$(../../tools/pkg typescript)/bin/tsc
rm -rf js/dist; $TSC -p js
build js/dist/client.wasm ""; build js/test/full.wasm server
{ rustc -V; cd js/dist; sha256sum client.wasm *.js; } > js/dist/BUILD
