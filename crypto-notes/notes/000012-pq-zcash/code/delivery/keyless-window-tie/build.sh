#!/bin/bash
# build.sh : programs go to bin/. Needs GCC, clang, OpenSSL, and AVX-512 with GFNI, VNNI, VPCLMULQDQ and the SHA instructions.
set -e; cd "$(dirname "$0")"; mkdir -p bin/o; S=../../shared; N=$S/proof-node; P=../../systems/one-proof-design/steps
A="-O3 -march=native -fopenmp -fno-strict-aliasing -w -DFORM=2 -DNW=6 -DFB0=1 -Isteps -Icommon -Ilink -I$N/batch -I$N/common"
X="g++ $A -std=c++17 -fpermissive"
[ -f bin/o/formats.o ] || { for f in $N/batch/*.c $N/common/blake3_batch.c; do gcc $A -mprefer-vector-width=512 -DTYPES='"types.h"' -c $f -o bin/o/$(basename $f .c).o & pids="$pids $!"; done; for p in $pids; do wait $p || exit 1; done; }
[ bin/link.obj -nt link/build.c -a bin/link.obj -nt link/queries.c ] || clang -O3 -march=native -mprefer-vector-width=512 -ffp-contract=fast -w -c link/build.c -o bin/link.obj || exit 1
for t in ${@:-step compile compile-hooks window seal wallet wallet-hooks epoch-tie epoch-tie-hooks probe tables}; do case $t in
  step) gcc $A -DHOOKS -I$P $P/step.c bin/o/*.o -lm -o bin/step;;
  compile) $X -O1 steps/compile.cc bin/o/{blake3,commit,formats}.o -o bin/$t;;
  compile-hooks) $X -O1 -DHOOKS steps/compile.cc bin/o/{blake3,commit,formats}.o -o bin/$t;;
  window) $X hash/window.cc bin/o/blake3.o -lcrypto -o bin/$t;;
  seal) $X steps/seal.cc bin/o/*.o -Wl,bin/link.obj -lcrypto -lm -lpthread -o bin/$t;;
  wallet) $X steps/wallet.cc bin/o/*.o -Wl,bin/link.obj -lcrypto -lm -lpthread -o bin/$t;;
  wallet-hooks) $X -DHOOKS steps/wallet.cc bin/o/*.o -Wl,bin/link.obj -lcrypto -lm -lpthread -o bin/$t;;
  epoch-tie) $X steps/epoch_tie.cc bin/o/*.o -Wl,bin/link.obj -lcrypto -lm -lpthread -o bin/$t;;
  epoch-tie-hooks) $X -DHOOKS steps/epoch_tie.cc bin/o/*.o -Wl,bin/link.obj -lcrypto -lm -lpthread -o bin/$t;;
  probe) gcc $A steps/probe.c bin/o/*.o -lm -o bin/$t;;
  tables) $X tables/tables.cc bin/o/*.o -o bin/$t;;
esac & q="$q $!"; done; for p in $q; do wait $p || exit 1; done
