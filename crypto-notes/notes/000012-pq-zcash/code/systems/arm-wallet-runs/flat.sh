#!/bin/bash
# flat.sh [x86 | measure]: the flat design's wallet proof, with the SHAKE signer and two inputs. Writes flat.out.
# The instances need OpenSSL 3.5, and the mode x86 needs AVX-512 with GFNI.
. "$(dirname "$0")/runs.sh"; P=$C/systems/flat-ledger-theorems/payment-proof; K=$C/shared/tower-kernels; cd "$W" || exit 1
F="-std=c++17 -O2 -DTEST -fno-strict-aliasing -w -Wno-narrowing -DBLD=\"$(printf %032d 0)\" -DSRC=\"$(printf %064d 0)\" -I$here -static"
if [ "$mode" = x86 ]; then S=$P X="g++ $F -march=native -mprefer-vector-width=512 -fno-aggressive-loop-optimizations -I$P -I$K -I$K/../flat-oracles"
else
  rm -rf avx2; python3 "$K/portable/port.py" "$P" "$P/portable" && python3 "$here/flat_neon.py" avx2 || exit 1
  S=avx2 X="$CLANG --driver-mode=g++ $F $ARM -DNEON_AVX2 -DNEON_CLEAN_INDEX -DA2 -Wno-c++11-narrowing -Iavx2 $C/shared/neon/blake3.s"
fi
for k in 128 256 512; do
  [ -f k$k.stm ] || python3 "$P/instance.py" $k k$k 5 $k 1 1 1 0 40 || { rm -f "k$k.stm"; exit 1; }
  $X -DKS=$k $here/flat_pay.cpp $S/circuit.cpp -o pay$k || exit 1
done
all() { for k in 128 256 512; do run $k ./pay$k k$k.stm k$k.wit; done; }
finish
