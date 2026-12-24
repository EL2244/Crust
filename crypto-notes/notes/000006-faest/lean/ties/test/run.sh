#!/bin/bash
# run.sh: compares the models in TfCore and FaestRust with Rust on the cases that src/main.rs prints. The crate is built for baseline
# AVX2 and for this machine, which selects other code for Keccak when AVX-512 is present. Both builds must print the same lines. As a control, one altered
# result must be seen to differ. It needs cargo, and lake with the project laid. Exit 0 is a pass.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cases() { RUSTFLAGS=$1 cargo ${CARGO_TOOLCHAIN:-} run -q --locked --bin model-cases --target-dir "$work/target"; }
cases -Ctarget-feature=+aes,+pclmulqdq,+avx2 > "$work/cases"
cases -Ctarget-cpu=native | cmp - "$work/cases"
cd ..
lake build --log-level=error -q FaestRust.Funs
# The interpreter calls compiled code for the fields, AES and Keccak.
leanc -shared -fPIC -O2 -DLEAN_EXPORTING -o "$work/spec.so" ../.lake/build/ir/Faest/Spec/{GF,AES}.c \
  ../../../000014-standards/lean/.lake/build/ir/Standards/{Basic,Fips197,Fips202}.c
run() { lake env lean --load-dynlib="$work/spec.so" --run test/Run.lean "$1"; }
run "$work/cases"
awk '$1 == "aes" && !done {$NF = $(NF - 2); done = 1} !seen[$1]++' "$work/cases" > "$work/altered"
if { run "$work/altered" || true; } | grep -x 'cases 32 faults 1'; then echo pass; else echo "the control failed"; exit 1; fi
