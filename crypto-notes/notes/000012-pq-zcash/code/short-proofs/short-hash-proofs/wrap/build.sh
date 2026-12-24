#!/bin/bash
# build.sh: builds bin/wrap, bin/compress, their test builds, bin/programs and the tests.
# Needs g++ 13 and AVX-512 with GFNI, VBMI2 and VPCLMULQDQ.
set -e
cd "$(dirname "$0")"
mkdir -p bin
S=../../../shared
CXX="g++ -std=gnu++17 -O3 -march=native -mprefer-vector-width=512 -fopenmp -fno-strict-aliasing -w -I$S/flat-proof"
LAYER="-I../../recursive-backend-block-proof/terminal -I$S/terminal-layers -I$S/terminal-common"
P=
for f in front table wrap; do $CXX -c $f.cpp -o bin/$f.o & P="$P $!"; done
$CXX -O1 -c emit.cpp -o bin/emit.o & P="$P $!"
$CXX programs.cpp -o bin/programs & P="$P $!"
for p in $P; do wait $p || exit 1; done
P=
$CXX wrap_main.cpp bin/{front,table,wrap,emit}.o -o bin/wrap & P="$P $!"
$CXX -DHOOKS wrap_main.cpp bin/{front,table,wrap,emit}.o -o bin/wrap-test & P="$P $!"
$CXX $LAYER compress.cpp bin/front.o -o bin/compress & P="$P $!"
$CXX -DHOOKS -DTOY $LAYER compress.cpp bin/front.o -o bin/compress-test & P="$P $!"
$CXX test_front.cpp bin/front.o -o bin/test_front & P="$P $!"
$CXX test_loader.cpp bin/front.o -o bin/test_loader & P="$P $!"
$CXX test_ties.cpp -o bin/test_ties & P="$P $!"
$CXX test_formats.cpp bin/{front,table,wrap,emit}.o -o bin/test_formats & P="$P $!"
for p in $P; do wait $p || exit 1; done
