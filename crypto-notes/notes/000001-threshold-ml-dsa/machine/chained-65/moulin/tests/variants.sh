#!/bin/bash
# variants.sh OUT NAME: builds OUT-NAME/lib.so from the code printed in OUT (rust: with overflow and bounds checks; clang3); sizes come from OUT/lib.so
H=$(cd "$(dirname "$0")" && pwd); O=$(cd "$1" && pwd) || exit 2; V=$O-$2; M=$([ $(uname -m) = aarch64 ] && echo armv8.2-a || echo x86-64-v3); mkdir -p $V; cp $O/coord.so $O/inplace $V/; cp $O/lib.so $V/size.so
case $2 in
rust) F='-C opt-level=2 -C codegen-units=4 -C debug-assertions -C overflow-checks'
  rustc --edition 2021 $F -A warnings --crate-type rlib --crate-name prog $O/rust/src/lib.rs -o $V/libprog.rlib &&
  rustc --edition 2021 $F -A warnings --crate-type cdylib --extern prog=$V/libprog.rlib $H/lib.rs -o $V/lib.so;;
clang3) clang -O3 -march=$M -w -fPIC -shared -I$O/c $H/lib.c -o $V/lib.so;;
esac && echo built $V
