# test.sh [time] : compares oracles.h with oracles.py in both forms, for AVX-512, AVX2 and plain x86-64, as C and as C++
cd "$(dirname "$0")" && mkdir -p build || exit 1
for f in 0 1; do for a in x86-64-v4 x86-64-v3 x86-64; do for c in gcc "g++ -xc++"; do
  $c -O2 -w -march=$a $([ $f = 1 ] && echo -DBLAKE2B_CHAIN) test.c -o build/test || exit 1
  if [ ! "$1" ]; then build/test > build/answers || bad=1; r=$(BLAKE2B_CHAIN=$f python3 test.py < build/answers) || bad=1; echo "BLAKE2B_CHAIN=$f $a $c:" $r
  elif [ "$c" = gcc ]; then echo "== $a"; build/test time || bad=1; fi
done; done; done; exit ${bad:-0}
