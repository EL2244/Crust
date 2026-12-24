#!/bin/bash
# usage: build.sh c|p [DIR]   builds the test programs of one suite and writes its vectors into DIR (default build/SUITE)
# suite p needs BLAKE3 = folder of the BLAKE3 C sources; both need OpenSSL
H=$(cd "$(dirname "$0")" && pwd); s=$1; O=${2:-$H/build/$s}; mkdir -p "$O" && cd "$O" || exit 1
case $s in c) b=0 o=compress;; p) b=80 o=whole;; *) exit 1;; esac
if [ $s != c ]; then
  : "${BLAKE3:?set BLAKE3 to the folder of the BLAKE3 C sources}"
  for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_{sse2,sse41,avx2,avx512}_x86-64_unix.S; do gcc -O3 -fPIC -c "$BLAKE3/$f" || exit 1; done
  ar rcs libb3.a blake3*.o || exit 1; x="-I$BLAKE3 libb3.a"
fi
for p in test:test sets:sets outer-$o:outer verify-lines:verify-lines; do g++ -std=c++17 -O2 -march=native -w -DFB=$b -I"$H/suite-$s" "$H/${p%:*}.cpp" -o ${p#*:} $x -lcrypto || exit 1; done
./test vec > vec.json; ./test rel > relation.json; ./outer > outer.txt
v(){ F=$(($1+b)) Q=1 ./sets "${@:2}" > /dev/null 2>&1; }
v 3 2 3072 7 16 17 6 10 2 113 7 0 vec-p5-short.json; v 4 2 1536 6 16 20 6 0 1 110 7 0 vec-p5-fast.json
if [ $s = c ]; then
  v 5 1 864 5 8 27 6 0 0 135 5 1 vec-plain-fast.json; v 6 1 4352 8 8 17 6 0 0 136 5 1 vec-plain-short.json
  v 7 3 3072 7 16 17 6 10 2 113 7 0 vec-p4-short.json; v 8 3 1536 6 16 20 6 0 1 110 7 0 vec-p4-fast.json
fi
