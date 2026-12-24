#!/bin/sh
# run.sh WORK: makes the circuits of the 128 kB variant and a chain, and runs the Lean validator on them, as in run.out.
# It needs Rust, Lean with Mathlib, about 30 GB of memory, 5 GB in WORK, and three quarters of an hour on 16 cores.
set -e
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/files" "$1/chain"; w=$(cd "$1" && pwd)
run() { python3 "$here/../../../lean/build.py" --exe systems/recursive-design-theorem/tools/Run.lean "$@"; }
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
# a copy of the code whose compression function can flip the top bit of the counter
cp -r "$here/../.." "$w/code"; src=$w/code/shared/recursive-proof; files=$w/code/systems/recursive-design-theorem/chain-files
flip='OTHER.load(std::sync::atomic::Ordering::Relaxed)'
sed -i -e '/^pub const START/i pub static OTHER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);'   -e "/^pub fn compress64/a let t = t ^ $flip;" -e "/^pub fn compress16/a let thi = thi.xor(V::splat32(($flip >> 32) as u32));" $src/prover/src/hash.rs
[ $(grep -c OTHER $src/prover/src/hash.rs) = 3 ] || { echo "hash.rs did not take its three edits" >&2; exit 1; }
sed -i 's/^fn other_cipher.*/fn other_cipher(on: bool) { OTHER.store((on as u64) << 63, std::sync::atomic::Ordering::Relaxed) }/' $files/src/main.rs
grep -q OTHER.store $files/src/main.rs || { echo "main.rs did not take its edit" >&2; exit 1; }
sh $src/circuits.sh cube-root "$w/circuits" > /dev/null || exit 1
[ -n "$(ls -A "$w/circuits" 2>/dev/null)" ] || { echo "circuits.sh did not make $w/circuits" >&2; exit 1; }
cargo run -q --release --manifest-path $files/Cargo.toml "$w/circuits" 40 0 "$w/chain"
[ -n "$(ls -A "$w/chain" 2>/dev/null)" ] || { echo "chain-files did not make $w/chain" >&2; exit 1; }
run files "$w/circuits" "$w/files"
[ -n "$(ls -A "$w/files" 2>/dev/null)" ] || { echo "Run.lean files did not make $w/files" >&2; exit 1; }
run chain "$w/files" "$w/chain"
run met "$w/files" "$w/chain"
