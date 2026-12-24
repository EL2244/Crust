#!/bin/bash
# build.sh KIND FROM OUT [FLAGS]: play.c on one build. KIND c: FROM holds prog.c (compiler CC); rust: FROM is a printed crate; binary: FROM holds image.s, image.spec and the header.
set -e; K=$(dirname "$(realpath "$0")"); T=${3:?}.d; rm -rf "$T"; mkdir -p "$T"; P="-O2 -w -I$K/../ct $K/play.c"
case $1 in
c) ${CC:-gcc} -O2 $4 -w -c $2/prog.c -o $T/prog.o; gcc $P -DENTRIES="$(sed -n 's/^void prog_\(\w*\)(const prog_io.*/X(\1)/p' $2/prog.h | tr '\n' ' ')" -I$2 $K/../ct/adapt.c $T/prog.o $4 -o $3;;
binary) n=$(basename $2/*.h .h); for f in $n.h image.s; do sed "s/${n}_/prog_/g; s/${n^^}_/PROG_/g; s/MOULIN_/PROG_/g; s/moulin_/prog_/g" $2/$f > $T/${f/$n/prog}; done
  gcc $P -DENTRIES="$(awk '$1 == "entry" {printf "X(%s) ", $2}' $2/image.spec)" -I$T $K/../ct/adapt.c $T/image.s -o $3;;
rust) F="--edition 2021 -C opt-level=2 -C panic=abort -A warnings ${4:--C debug-assertions -C overflow-checks}"
  sed "s/entries!(ENTRIES)/entries!($(sed -n 's/^pub fn \(\w*\)(io: &mut dyn Io, work.*/"\1" \1/p' $2/src/lib.rs | tr '\n' ' '))/" $K/../ct/adapt.rs > $T/adapt.rs
  rustc $F --crate-type rlib --crate-name prog $2/src/lib.rs -o $T/libprog.rlib; rustc $F --crate-type staticlib --extern prog=$T/libprog.rlib $T/adapt.rs -o $T/adapt.a; gcc $P $T/adapt.a -o $3;;
esac; rm -r "$T"
