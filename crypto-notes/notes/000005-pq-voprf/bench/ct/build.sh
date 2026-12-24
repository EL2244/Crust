#!/bin/bash
# build.sh OUT [BUILD...]: the adapter in eight links, OUT/BUILD/0..7/x.so. TARGET names another target, and CC its compiler.
#   release   the build that programs get; whole   the same for x86-64-v3
#   marked    the marks of code/ct call ct_public, for the tools that follow secrets
#   marked-default, -2, -s, -z   the same under Cargo's default release profile and at these levels of optimisation
#   marked+FAULT   the same with a fault of mark.py; marked+memcheck   the same for Memcheck on aarch64
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct; out=$(realpath -m "$1"); shift
target=${TARGET:-$(rustc -vV | sed -n 's/^host: //p')}; [ -n "${TARGET:-}" ] || make -s -C "$kit"
for build in ${*:-release}; do (
    flags='--cfg getrandom_backend="custom"'; cd "$here"
    case $build in
    whole) flags+=' -Ctarget-cpu=x86-64-v3' ;;
    marked*) flags+=' --cfg sylvanite_ct_check'
        copy=$out/$build/tree/notes/n; rm -rf "$out/$build/tree"; mkdir -p "$copy" "$out/$build/tree/tools/ct"; cp "$kit/ct.rs" "$out/$build/tree/tools/ct"
        tar c -C ../.. --exclude=target --exclude=out --exclude=node_modules Cargo.toml rust-toolchain.toml code vectors tools/ct bench/ct | tar x -C "$copy"
        python3 mark.py "$copy" $(sed -n 's/.*+//p' <<< $build); cd "$copy/bench/ct" ;;&
    marked-default) export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 ;;
    marked-2) export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_PROFILE_RELEASE_OPT_LEVEL=2 ;;
    marked-[sz]) export CARGO_PROFILE_RELEASE_OPT_LEVEL=${build#*-} ;;
    esac
    RUSTFLAGS="$flags ${MORE:-}" cargo build -q --locked --release --target $target --target-dir "$out/target/$build"
    bash "$kit/link.sh" "$out/$build" x "$out/target/$build/$target/release/libct_adapter.a" ${LINK:--lpthread -ldl}
) done
