#!/bin/sh
# usage: sh run.sh   writes out/; x86-64 with AVX-512 IFMA
. "$(dirname "$0")/../../keep.sh"
needs avx512ifma avx512_vbmi2
vary counts.txt python3 count.py ../../../code/small
