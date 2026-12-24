#!/bin/sh
# Counts the distinct hash calls of the BLAKE3 wallet proof, in a copy of the prover that logs them.
set -e
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
shared=$here/../../shared/blake3-proof
cp -r "$shared/prover" "$shared/Cargo.lock" "$here/../../rust-toolchain.toml" "$work"
sed 's/^members = .*/members = ["prover"]/' "$shared/Cargo.toml" > "$work/Cargo.toml"
if cmp -s "$shared/Cargo.toml" "$work/Cargo.toml"; then echo "Cargo.toml did not take its edit" >&2; exit 1; fi
src=$work/prover/src
sed -i 's/^pub fn compress(/fn compress_raw(/; s/^pub unsafe fn compress16(/unsafe fn compress16_raw(/' "$src/hash.rs"
grep -q 'fn compress_raw(' "$src/hash.rs" && grep -q 'fn compress16_raw(' "$src/hash.rs" || { echo "hash.rs did not take its two edits" >&2; exit 1; }
cat "$here/prover-calls/log.rs" >> "$src/hash.rs"
cp "$here/prover-calls/count.rs" "$src/bin/count.rs"
cd "$work"
RUSTFLAGS="-C target-cpu=native" cargo build --quiet --release -p prover --bin count
RAYON_NUM_THREADS=1 target/release/count 11,49,1,1,8,0,512,6,12,48,18,4,12,28,19
