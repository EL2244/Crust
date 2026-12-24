#!/bin/bash
# BLAKE3 = folder of the BLAKE3 C sources
set -e; cd "$(dirname "$0")"; B=build; mkdir -p $B
for f in blake3 blake3_dispatch blake3_portable; do gcc -O2 -fPIC -c -DBLAKE3_NO_AVX512 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 "$BLAKE3/$f.c" -o $B/$f.o; done
C="g++ -std=c++17 -O2 -march=native -w"; python3 taps.py
bash ../../../shared/row-layout/build.sh $B
for f in 85 86 87 89; do set -- $(grep "^. $f " ../reference/formats.txt); r=$1; shift
  F="-DPAR=$(echo $* | tr ' ' ,) $([ $r = 1 ] || echo -DHID=20 -DREL=relP5) -I$B expander.cpp $B/blake3*.o"
  $C -I"$BLAKE3" $F -o $B/params-$f; $C -I"$BLAKE3" $F -shared -Wl,-Bsymbolic -fPIC -o $B/$f.so; $B/params-$f > $B/$f.json; done
