#!/bin/bash
# translate.sh            writes Rust/Gen/{Types,Funs}.lean from the crate in ../code
# translate.sh --check    fails if they differ from what the crate gives for x86-64 and aarch64, with debug assertions off and on
# translate.sh --to DIR CODE   writes DIR/{Types,Funs}.lean from the crate in CODE
# translate.sh --calls CODE    fails if the merging of equal calls drops a call that matters from the crate in CODE, as --check does
# CHARON and AENEAS are what tools.sh builds. Rust's libraries are built from rust-src.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# What Rust/Spec/Outside.lean models or leaves unknown, and destructors, which Aeneas does not run.
outside=(cpu keccak rng ct::barrier ct::audit kernels::scrub::imp kernels::frodo::{x86_64,aarch64,absent} frodo::kernel frodo::buf::address
  secret::{wipe_bytes,wipe_lanes,Operation,_::begin} sha3::{keccak_detect,kernel_permute,kernel_permute_pair} error::refuse)
methods=(generate from_bytes from_seed expose_bytes expose_seed encapsulation_key encapsulation_key_bytes {en,de}capsulate{,_with}
  bytes algorithm expose as_ref {decapsulation_key,seed_form,encapsulation_key,ciphertext,shared_secret}_len)
options=(--include core::num::_::wrapping_neg --opaque zeroize --opaque '{impl core::ops::drop::Drop for _}')
for p in "${outside[@]}"; do options+=(--opaque crate::$p); done
for p in "${methods[@]}"; do options+=(--start-from-if-exists crate::frodo::_::$p --start-from-if-exists crate::frodo::ephemeral::_::$p); done
for p in {,ephemeral::E}FRODO_{640,976,1344}_{AES,SHAKE}; do options+=(--start-from crate::frodo::$p); done
for p in Ciphertext EncapsulationKey; do options+=(--start-from "{impl core::clone::Clone for crate::frodo::$p}"); done
options+=(--start-from '{impl core::convert::AsRef for crate::frodo::Ciphertext}::as_ref')
translate() { # DIR ARCH DEBUG
  local out=$tmp/$1; mkdir "$out"
  (cd "${code:-$here/../code}"; CARGO_TARGET_DIR=$out/t CARGO_BUILD_BUILD_DIR=$out/b "${CHARON:-charon}" cargo --preset=aeneas --sysroot default --abort-on-error "${options[@]}" \
    --dest-file "$out"/fastfrodo.llbc -- -q --lib --locked -Zbuild-std --target "$2"-unknown-linux-gnu --config profile.dev.debug-assertions="$3" --config profile.dev.overflow-checks=true)
  "${AENEAS:-aeneas}" -backend lean -dest "$out" -subdir Rust/Gen -split-files -filter-trait-methods -no-progress-bar -sequential -abort-on-error "$out"/fastfrodo.llbc > "$out"/log
  rm "$out"/Rust/Gen/*_Template.lean
  sed -i 's/^import Rust.Gen.TypesExternal$/import Rust.Spec.Types/; s/^import Rust.Gen.FunsExternal$/import Rust.Spec.Outside/' "$out"/Rust/Gen/*
  sed -i 's/^namespace fastfrodo$/&\n\nvariable [Outside]/' "$out"/Rust/Gen/Funs.lean
  python3 "$here"/tools/draws.py "$out"/Rust/Gen/Funs.lean > "$out"/drawing
}
if [ -z "${1:-}" ]; then translate x x86_64 false; cp "$tmp"/x/Rust/Gen/* "$here"/Rust/Gen/; exit; fi
if [ "$1" = --to ]; then code=$3; translate x x86_64 false; mkdir -p "$2"; cp "$tmp"/x/Rust/Gen/* "$2"/; exit; fi
# Aeneas merges equal calls; without that pass the calls of what is outside, of closures and of the functions that read the random source are the same.
calls() {
  grep -oE "\b(cpu|rng|ct\.(barrier|audit)|frodo\.kernel|frodo\.buf\.address|secret\.(wipe|Operation)|sha3\.ke)[a-zA-Z_0-9.]*" "$tmp"/"$1"/Rust/Gen/Funs.lean | sort | uniq -c
  grep -owF -e call_once -f "$tmp"/"$1"/drawing "$tmp"/"$1"/Rust/Gen/Funs.lean | sort | uniq -c
}
unmerged() { [ -n "$(calls x)" ]; diff <(calls x) <(calls kept) || exit 3; }
if [ "$1" = --calls ]; then code=$2; translate x x86_64 false; KEEP_CALLS=1 translate kept x86_64 false; unmerged; exit; fi
[ "$1" = --check ] || { echo "unknown option $1" >&2; exit 2; }
translate x x86_64 false & translate debug x86_64 true & translate arm aarch64 false & translate arm-debug aarch64 true &
KEEP_CALLS=1 translate kept x86_64 false &
for _ in 1 2 3 4 5; do wait -n; done
for d in x debug arm arm-debug; do for f in Types Funs; do diff "$here"/Rust/Gen/$f.lean "$tmp"/$d/Rust/Gen/$f.lean; done; done
unmerged
echo "translate.sh: same"
