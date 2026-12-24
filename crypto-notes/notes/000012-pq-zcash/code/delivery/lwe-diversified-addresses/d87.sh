#!/bin/sh
# d87.sh tables | test | vectors | build: the C code of D87. build makes bin/d87-TARGET for time.sh.
cd "$(dirname "$0")" || exit 1; mkdir -p bin; G="gcc -O3 -fno-strict-aliasing -Ibin -Wno-psabi"
python3 ../../shared/cell-prototype/delivery/c/table.py 14 230 32256 discrete 170 > bin/d87_tables.h 2> /dev/null || exit 1
echo "static const unsigned char TEXT[] = {$(od -An -v -tu1 d87.txt | sed 's/[0-9][0-9]*/&,/g')};" >> bin/d87_tables.h
case $1 in
test) $G -march=native d87.c -o bin/d87 -lm || exit 1; bin/d87 test 15000 || exit 1
  for t in x86-64 x86-64-v2 x86-64-v3 native; do $G -march=$t d87.c -o bin/d87 -lm || exit 1
    bin/d87 vectors | cmp -s - d87_vectors.txt || { echo "vectors differ for -march=$t"; exit 1; }; echo "vectors reproduced for -march=$t"; done
  python3 d87.py;;
vectors) $G -march=native d87.c -o bin/d87 -lm || exit 1; bin/d87 vectors > d87_vectors.txt;;
build) for t in sse4:x86-64-v2 avx2:x86-64-v3 "avx512:native -mprefer-vector-width=512"; do $G -march=${t#*:} d87.c -o bin/d87-${t%%:*} -lm || exit 1; done;;
esac
