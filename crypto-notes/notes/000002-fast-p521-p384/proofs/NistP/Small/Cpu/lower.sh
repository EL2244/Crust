#!/bin/bash
# lower.sh CODE: LLVM's IR of small.rs and vec.rs with the crate (../Rust/lower.py), and of c/cpu.c by clang with its own headers
set -e; c=$(realpath $1); cd "$(dirname "$0")"
for t in x86_64-unknown-linux-gnu:x86 aarch64-unknown-linux-gnu:a64; do
  python3 ../Rust/lower.py $c ${t%:*} small-${t#*:}.ll ../Cpu/small.rs
  clang-18 --target=${t%:*} $([[ $t != aarch64* ]] || echo -moutline-atomics) -std=c99 -O2 -Xclang -disable-llvm-passes -S -emit-llvm -I$c/c -o - $c/c/cpu.c | opt-18 -S -passes=sroa |
    grep -v -E '^(;|source_filename|$)' | sed -E 's/ +; preds = .*//; s/^(![0-9]+ = !\{i64 )[0-9]{3,}.*/\10}/' |
    if [ "$STRIP" ]; then grep -v -E '^(!|attributes| *call void @llvm.lifetime)' | sed -E '/^@/!s/(, ![a-z.]+ ![0-9]+| #[0-9]+)+( \{)?$/\2/'; else cat; fi > cpu-${t#*:}.ll
  PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../Rust python3 -c 'import refuse, sys; refuse.library(sys.stdin.read())' < cpu-${t#*:}.ll
done
python3 ../Rust/lower.py $c x86_64-unknown-linux-gnu vec-x86.ll ../Cpu/vec.rs
