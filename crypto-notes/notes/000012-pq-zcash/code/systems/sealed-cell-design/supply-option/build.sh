#!/bin/sh
# build.sh PROGRAM OUTPUT ROUNDS [-D flags]: values, short (the seal K0) or long (the seal L). Needs AVX-512, GFNI, VPCLMULQDQ and SHA-NI.
set -e
p=$1; o=$2; r="-DHR=$3 -DVALUE -DNTY=1"; shift 3
s=$(dirname "$0"); c=$s/../../..; f=$c/short-proofs/short-block-proof/prover; b=$c/short-proofs/short-batch-proof/prover; k=$c/shared/keccak-batch
cxx="g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w $r -I$s -I$f -I$c/shared/tower-kernels -I$c/recursion/oracle-free-merging/src"
cc="gcc -O2 -march=native -fno-strict-aliasing -w $r -I$s -I$f -I$b -I$k -I$k/../binary-kernels $*"
case $p in
values) $cxx $s/values.cpp -o $o || exit 1;;
short) $cxx -c $f/package.cpp -o $o.o || exit 1
  $cc -DHIDDEN -DSBP -DPIN1 $s/seal.c $f/front.c $k/transcript.c $k/layers.c $f/keel.c $b/plain_layers.c $b/outer_table.c $b/pinned_commit.c $o.o -o $o -lm -lstdc++ || exit 1; rm "$o.o";;
long) $cxx -c $f/package.cpp -o $o.o || exit 1
  $cc -DLONG -DGAPN $s/seal.c $f/front.c $s/long.c $k/transcript.c $k/layers.c $c/recursion/cross-prover-batching/pcs.c $o.o -o $o -lm -lstdc++ || exit 1; rm "$o.o";;
esac
