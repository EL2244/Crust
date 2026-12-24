#!/bin/bash
# variants.sh OUT NAME: builds OUT-NAME/lib.so from the code printed in OUT (rust: with overflow and bounds checks; asan: under sanitizers); sizes come from OUT/lib.so
H=$(cd "$(dirname "$0")" && pwd); O=$(cd "$1" && pwd) || exit 2; V=$O-$2; mkdir -p $V; cp $O/coord.so $O/inplace $V/; cp $O/lib.so $V/size.so
case $2 in
rust) F='-C opt-level=2 -C codegen-units=4 -C debug-assertions -C overflow-checks'
  rustc --edition 2021 $F -A warnings --crate-type rlib --crate-name prog $O/rust/src/lib.rs -o $V/libprog.rlib &&
  rustc --edition 2021 $F -A warnings --crate-type cdylib --extern prog=$V/libprog.rlib $H/lib.rs -o $V/lib.so;;
asan) gcc -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all -fPIC -shared -I$O/c $H/lib.c -o $V/lib.so;;      # run with LD_PRELOAD=$(gcc -print-file-name=libasan.so)
esac && echo built $V
