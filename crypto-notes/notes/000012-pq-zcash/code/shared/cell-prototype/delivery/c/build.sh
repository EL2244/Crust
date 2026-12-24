#!/bin/sh
# build.sh SET: builds and runs the C prototype of SET = l24, l34 or l35 (digits: rank of the key, rank of the sender's coins); a second argument avx512, avx2 or sse4.2 builds for that target and adds timings
# X = ranks, eta, bits of ek, u, v; the sampler table has deviation 23 at key rank 3 and 29 at key rank 2
cd "$(dirname "$0")"; T=table23.h
case $1 in l34) X="3 4 2 11 14 4";; l35) X="3 5 3 11 14 4";;
  l24) X="2 4 2 10 14 4"; T=table29.h; [ -f $T ] || python3 table.py 29 504 1024 > $T 2> /dev/null;; esac
case $2 in avx512) M="-march=native -mprefer-vector-width=512 -DLN=8";; avx2) M="-mavx2 -mbmi2 -DLN=4";; sse4.2) M="-msse4.2 -DLN=2";; *) M="-march=native -DLN=4";; esac
set -- $X $2
gcc -O3 $M -fno-strict-aliasing -w -DTAB="\"$T\"" -DKS=$1 -DKR=$2 -DETA=$3 -DBK=$4 -DBU=$5 -DBV=$6 kem.c -o kem -lm && ./kem $7
