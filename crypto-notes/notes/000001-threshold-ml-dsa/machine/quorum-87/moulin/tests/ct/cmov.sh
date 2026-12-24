#!/bin/bash
# cmov.sh WORK [DIR]: cargo, started in DIR (default ../../gen/rust) with the present variables, builds the sample cmov.rs without a jump on a sign, and with one
# if the pass is turned on again (the control). It tests how flags reach rustc, not a build of the print. WORK is new and outside the tree; x86-64 only.
set -eu; trap 'exit 2' ERR; H=$(dirname "$(realpath "$0")"); case $(realpath -m "$1")/ in "$(realpath "$H/../../..")"/*) echo "VOID: in the tree"; exit 2;; esac; mkdir "$1"; W=$(realpath "$1"); mkdir "$W/src"
cp "$H/cmov.rs" "$W/src/lib.rs"; { cat "$H/../../gen/rust/Cargo.toml"; echo '[workspace]'; } > "$W/Cargo.toml"; cd "${2:-$H/../../gen/rust}"
printf '#!/bin/sh\nexec "$@" -C llvm-args=-x86-cmov-converter=true\n' > "$W/on"; chmod +x "$W/on"
jumps() { CARGO_BUILD_BUILD_DIR=$W/$1 cargo build -q --release --offline --manifest-path "$W/Cargo.toml" --target-dir "$W/$1"
  objdump -d "$W/$1/release/libprog.rlib" 2> /dev/null | awk '/>:$/ {s = /<sample>/; k += s} s && /\tjn?s / {n++} END {print k ? n + 0 : "none"}'; }
a=$(jumps a); b=$(RUSTC_WRAPPER=$W/on jumps b)
case $a,$b in none,*|*,none|*,0) echo "VOID: $a, control $b"; exit 2;; 0,*) echo PASSED;; *) echo "FAILED: $a"; exit 1;; esac
