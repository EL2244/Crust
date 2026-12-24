#!/bin/bash
# build.sh OUT [record|link]: links the binaries for this processor as OUT/@/PROGRAM.so, and records calls of entries in OUT/calls/PROGRAM
# and of procedures in OUT/parts/PROGRAM. Recording needs x86-64; the records serve both architectures.
set -e; H=$(dirname "$(realpath "$0")"); M=$H/../../../machine; T=$H/../../../../../tools/ct; mkdir -p "$1"; O=$(realpath "$1")
A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); ulimit -S -s 1000000
one() { local p=$1 I=$M/$1/moulin/binary/gen/$A W=$O/world/$1; mkdir -p $W; python3 -B $H/parts.py $p $A $W
  set -- $W/parts.s -I$I -I$W -DPROGRAM=\"$p\" "-DENTRIES=$(awk '$1 == "entry" {printf "X(%s)", $2}' $I/image.spec)"
  [ "$what" = record ] || bash $T/link.sh $O $p $H/adapter.c "$@"
  [ "$what" != link ] || return 0
  make -s -C $M/$p/moulin/binary OUT=$W; cc -O2 -shared -fPIC $H/touched.c -o $W/touched.so
  [ -d $O/calls/$p ] || python3 -B $H/record.py $p $W $O/calls/$p > $W.txt
  cc -O2 -I$T $H/capture.c "$@" -o $W/capture; mkdir -p $O/parts/$p; $W/capture $O/calls/$p $O/parts/$p; }
# The tests of the calling program of quorum-65 are a binary of their own, with another prefix; their calls come from nine demos.
caller() { local P=$M/quorum-65/moulin W=$O/world/caller; local I=$P/binary/gen-caller/$A; mkdir -p $W; : > $W/parts.h
  sed 's/checks_/moulin_/g' $I/checks.h > $W/moulin.h; { sed 's/checks_/moulin_/g' $I/image.s; echo '.globl enter, part_at; .set enter, moulin_image; .set part_at, moulin_image'; } > $W/image.s
  [ "$what" = record ] || bash $T/link.sh $O caller $H/adapter.c $W/image.s -I$W -DPROGRAM=\"caller\" "-DENTRIES=$(awk '$1 == "entry" {printf "X(%s)", $2}' $I/image.spec)"
  [ "$what" != link ] && [ ! -d $O/calls/caller ] || return 0
  make -s -C $P/binary OUT=$W SPY=$H/overhear.c WRAP=-Wl,--wrap=checks $W/moulin $W/coord
  for i in {0..8}; do mkdir -p $W/heard/$i; HEARD=$W/heard/$i MOULIN_UNLOCKED=1 COORD_WAIT=30000 bash $P/caller/demo.sh $W $W/demo$i &> $W/demo$i.log; done
  python3 -B $H/overheard.py $I/image.spec $W/heard $O/calls/caller > $W.txt; }
what=$2; caller & jobs=$!; for p in ${ONLY-quorum-65 quorum-87 chained-65 chained-44}; do one $p & jobs+=" $!"; done
for j in $jobs; do wait $j; done
