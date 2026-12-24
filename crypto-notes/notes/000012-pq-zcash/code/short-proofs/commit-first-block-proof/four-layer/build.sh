#!/bin/bash
# build.sh : the four-layer proof's prover, verifier and check, with test builds, in ../bin/four-layer/.
# The sources are those of ../../flat-wallet-proof/dials, compiled with BARE=1. Needs AVX-512 with GFNI and VPCLMULQDQ.
set -e; cd "$(dirname "$0")"; O=../bin/four-layer; mkdir -p $O; D=../../flat-wallet-proof; S=../../../shared
X="g++ -std=gnu++17 -fpermissive -O3 -fopenmp -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w
   -I$D/common -I$S/flat-proof -I$S/binary-kernels -DTH_HI=0xda7b3ea2b391b469ull -DTH_LO=0x8187d87b4f75eff8ull
   -DBARE=1 -DCERTIFIED=\"$PWD/certified.h\" -DCODEID=0"
D=$D/dials; P="-DCKLIB $D/prover.cpp $D/check.cpp $D/codec.cpp"
$X $P -o $O/prover & p1=$!; $X -DHOOKS $P -o $O/prover_test & p2=$!
$X -O1 $D/verifier.cpp -o $O/verifier; $X -O1 -DHOOKS $D/verifier.cpp -o $O/verifier_test; $X $D/codec.cpp $D/check.cpp -o $O/check
$X -DHOOKS $D/codec.cpp $D/check.cpp -o $O/check_test
$X -O2 $D/shape_search.cpp -o $O/shape_search
wait $p1 || exit 1; wait $p2 || exit 1
