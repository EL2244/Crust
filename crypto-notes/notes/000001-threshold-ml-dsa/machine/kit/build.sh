#!/bin/bash
# build.sh GEN OUT [variant...]: drivers for the printed code under several compilers, levels and sanitizers
G=$(realpath "$1"); O=$2; T=$(dirname "$(realpath "$0")"); shift 2; mkdir -p "$O"
D=$T/drv
W="-std=c99 -Wall -Wextra -Wconversion -Wno-unused-function"
c() { n=$1; shift; "$@" -I "$G/c" "$D/procs.c" -o "$O/$n" 2> "$O/$n.log" || echo "FAILED $n"; }
r() { n=$1; shift; mkdir -p "$O/$n.d"; rustc "$@" --edition 2021 --crate-type lib --crate-name prog --cfg 'feature="procs"' "$G/rust/src/lib.rs" -o "$O/$n.d/libprog.rlib" 2> "$O/$n.log" &&
      rustc -O --edition 2021 "$D/procs.rs" --extern prog="$O/$n.d/libprog.rlib" -o "$O/$n" 2>> "$O/$n.log" || echo "FAILED $n"; }
for v in ${@:-gcc-O0 gcc-O1 gcc-O2 gcc-O3 gcc-Os gcc-v3 clang-O0 clang-O1 clang-O2 clang-O3 clang-Os clang-v3 gcc-san clang-san clang-msan rust-checked rust-O1 rust-O3 rust-v3 rust-Os}; do case $v in
  gcc-O*|clang-O*) c $v ${v%-*} $W -${v#*-};;
  gcc-v3|clang-v3) c $v ${v%-*} $W -O3 -march=x86-64-v3;;
  gcc-v4|clang-v4) c $v ${v%-*} $W -O3 -march=x86-64-v4;;
  gcc-san) c $v gcc $W -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all;;
  clang-san) c $v clang $W -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all;;
  clang-msan) c $v clang $W -O1 -g -fsanitize=memory;;
  rust-checked) r $v -C opt-level=2 -C overflow-checks=on -C debug-assertions=on;;
  rust-O1) r $v -C opt-level=1;; rust-O2) r $v -C opt-level=2;; rust-O3) r $v -C opt-level=3;; rust-Os) r $v -C opt-level=s;;
  rust-v3) r $v -C opt-level=3 -C target-cpu=x86-64-v3;;
esac; done
