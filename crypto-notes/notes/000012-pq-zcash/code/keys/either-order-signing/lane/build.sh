#!/bin/bash
# build.sh: builds the lane's programs into bin/, with the suffix -many for the many-message scheme.
# Needs g++, cargo, and AVX-512 with VBMI, VNNI, IFMA, GFNI and VPCLMULQDQ.
set -e; cd "$(dirname "$0")"; mkdir -p bin; K=../../../shared
(cd "$K/shifted-keys" && cargo build --release -q)
B=$K/wallet-proof/batch; N=$K/proof-node/batch; T=../../../short-proofs/short-tower-block
[ -f $B/bin/layers.o ] || bash $B/build.sh
S="$K/shifted-keys/target/release/libshifted_keys.a -lpthread -ldl -lm"
for s in ${@:-one many}; do
  X="g++ -std=gnu++17 -fpermissive -O3 -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w -I$K/binary-kernels -I$K/shifted-keys/include"
  m=; [ $s = one ] || { m=-many; X="$X -DMANY"; }
  Y="$X -fopenmp -DPROG_EMAP -I$K/flat-proof"; G="-DFORM=1 -DFB0=1 -DNW=2 -DFIN_TERMS=48 -DLANE -iquote $N -iquote $N/../common"
  $X alone.cpp $S -o bin/alone$m & p=$!
  $Y -I$B prove.cc $B/bin/{layers,opening,commit,blake3}.o -o bin/prove$m & p="$p $!"
  $Y -I$B -DHOOKS prove.cc $B/bin/{layers,opening,commit,blake3}.o -o bin/prove_test$m & p="$p $!"
  $Y -O1 $G $B/compile.cc $B/bin/{commit,blake3,formats}.o -o bin/compile$m & p="$p $!"
  $Y -O1 $G -DHOOKS $B/compile.cc $B/bin/{commit,blake3,formats}.o -o bin/compile_test$m & p="$p $!"
  $Y -O1 $G -I$T $T/compile_client.cc $B/bin/{commit,blake3,formats}.o -o bin/compile-client$m & p="$p $!"
  $Y -O1 $G -DHOOKS -I$T $T/compile_client.cc $B/bin/{commit,blake3,formats}.o -o bin/compile-client-test$m & p="$p $!"
  for q in $p; do wait $q; done
done
