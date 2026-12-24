#!/bin/bash
# mklib.sh IMG C OUT: OUT/lib.so for ../tests/world.py, with the entries of the binary IMG in the place of those printed in C/c
set -e; H=$(cd "$(dirname "$0")" && pwd); I=$1; C=$2; O=$3; mkdir -p $O/c; cp $C/c/prog.c $C/c/prog.h $O/c/; touch $O/inplace; [ -f $O/image.o ] || as $I/image.s -o $O/image.o
E=$(awk '$1 == "entry" {print $2}' $I/image.spec); W=$(awk '$1 == "entry" && $4 > w {w = $4} END {print w}' $I/image.spec)
{ echo '#include <stdint.h>'; echo "static uint64_t big[$W / 8];"
  for e in $E; do echo "void moulin_$e(const void *, void *, void *, uint64_t, void *, uint64_t, void *, uint64_t, void *, uint64_t, void *, uint64_t, void *, uint64_t);"; done
  sed "$(for e in $E; do printf 's/  prog_%s(io, work, .*/  moulin_%s(io, big, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], a[5], n[5]);/;' $e $e; done)" $C/c/prog_procs.c; } > $O/c/prog_procs.c
gcc -O1 -w -fPIC -shared -I$O/c $H/../tests/lib.c $O/image.o -o $O/lib.so
