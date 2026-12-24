#!/bin/sh
# build.sh PROGRAM OUTPUT [-D flags]
set -e
p=$1; o=$2; shift 2
s=$(dirname "$0"); b=$s/../../short-batch-proof/prover; k=$s/../../../shared/keccak-batch
cc="gcc -O2 -march=native -fno-strict-aliasing -w -I$s -I$b -I$k -I$k/../binary-kernels -DHIDDEN -DSBP -DPIN1 $*"
back="$k/transcript.c $k/layers.c $s/keel.c $b/plain_layers.c $b/outer_table.c $b/pinned_commit.c"
read="$k/transcript.c $k/layers.c $s/reader.c $s/decode.c $b/plain_layers.c $b/outer_table.c $s/read_outer.c"
cxx="g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I$s -I$s/../../../shared/tower-kernels -I$s/../../../recursion/oracle-free-merging/src"
case $p in
wallets) $cxx $s/wallets.cpp -o $o || exit 1;;
block|test_cuts|test_forgeries) $cxx -c $s/package.cpp -o $o.o || exit 1; $cc $s/$p.c $s/front.c $back $o.o -o $o -lm -lstdc++ || exit 1; rm "$o.o";;
test_bodies) $cxx -c $s/package.cpp -o $o.o || exit 1; $cc $s/$p.c $s/front.c $read $o.o -o $o -lm -lstdc++ || exit 1; rm "$o.o";;
test_reader) $cc $s/$p.c $read -o $o -lm || exit 1;;
*) $cc $s/$p.c $back -o $o -lm || exit 1;;
esac
