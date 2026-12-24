#!/bin/bash
# mkcoord.sh PRINT OUT.so: the coordinator of caller/ with one added line that keeps the input of Assemble
set -e; H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); cp $H/../../caller/* $T/
sed -i -E 's/prog_j_asm\(&io, &W, e, 0, e, 0, in, ([0-9]+),/memcpy(last_asm, in, \1), asm_calls++; &/' $T/coord_rounds.h; [ $(grep -c last_asm $T/coord_rounds.h) = 1 ]
echo 'unsigned char last_asm[9000]; int asm_calls;' > $T/keep.h
gcc -O2 -fopenmp -w -fPIC -shared -include $T/keep.h -I$1/c $T/coord.c -o $2; rm -r -- "$T"
