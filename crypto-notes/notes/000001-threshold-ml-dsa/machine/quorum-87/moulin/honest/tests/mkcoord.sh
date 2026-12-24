#!/bin/bash
# mkcoord.sh C_DIR OUT.so: the coordinator of caller/ on the printed code in gen-phase/, with one line that keeps the input of Assemble in the form of asm
set -e; H=$(cd "$(dirname "$0")" && pwd); M=${MOULIN:-$H/../..}; T=$(mktemp -d); cp $M/gen-phase/* $T/; A='  uint64_t ok = p_assemble(k, sig, z, A, pub + 8192,'
[ $(grep -c "$A" $T/prog.c) = 1 ]; sed -i "s/$A/  keep(k, w, z, pub + 8192);\n&/" $T/prog.c
echo 'unsigned char last_asm[12066]; int asm_calls; static void keep(long k, unsigned short *w, unsigned *z, const unsigned char *pk) { asm_calls++;
  for (int i = 0; i < 12066; i++) last_asm[i] = i < 2592 ? pk[i] : i < 2594 ? k >> 8 * (i % 2) : i < 6690 ? (w[i / 2 - 1297] - 512) >> 8 * (i % 2) : z[(i - 6690) / 3] >> 8 * ((i - 6690) % 3); }' > $T/keep.h
gcc -O1 -w -fPIC -include $T/keep.h -I$T -c $M/caller/core.c -o $T/core.o; gcc -O1 -w -fPIC -I$M/gen-batch -c $M/caller/batchcoord.c -o $T/batchcoord.o
gcc -O1 -fopenmp -w -fPIC -shared -I$1 $M/caller/coord.c $T/core.o $T/batchcoord.o -o $2; rm -r -- "$T"
