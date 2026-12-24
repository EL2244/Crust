#!/bin/bash
# build.sh [target..] : binaries go to bin/; included sources are in ../../shared. Needs AVX-512 with GFNI and VPCLMULQDQ.
# terminal: SHAKE256; terminal-12: TurboSHAKE256 (12 Keccak rounds); terminal-toy: uncertified toy shapes, digests can be shortened; terminal-avx2, terminal-avx2-gfni: check proofs on AVX2, without and with 256-bit GFNI and VPCLMULQDQ; suffix -hooks: checks can be deleted
cd "$(dirname "$0")"; mkdir -p bin/o; S=../../shared; N=$S/proof-node
A="${OPT:--O3} -march=native -fopenmp -fno-strict-aliasing -w"; P="g++ $A -std=c++17"; B="-DNW=2 -DFB0=1 -I$N/batch -I$N/common"
beside() { "$@" & jobs="$jobs $!"; }   # the programs are compiled side by side
term() { beside $P $2 -Iterminal -I$S/terminal-layers -I$S/terminal-common terminal/terminal.cpp -o bin/$1; }
for t in ${@:-terminal terminal-hooks terminal-toy terminal-12 terminal-avx2 terminal-avx2-gfni compile-batch compile-batch-hooks tag-reference}; do case $t in
 terminal) term $t;; terminal-hooks) term $t -DHOOKS;; terminal-avx2*) term $t "-march=haswell -mpclmul $([ $t = terminal-avx2 ] || echo -mgfni -mvpclmulqdq) -Wno-psabi -include $S/terminal-common/avx2.h";; terminal-12) term $t -DKR=12;; terminal-toy) term $t -DTOY;;
 compile-batch*) for f in blake3 commit formats; do [ -f bin/o/$f.o ] || gcc $A $B -c $N/batch/$f.c -o bin/o/$f.o; done
  beside $P -O1 -fpermissive -DPROG_EMAP $B $([ ${t%-hooks} = $t ] || echo -DHOOKS) -DTAGS=1 $S/terminal-common/compile_batch.cc bin/o/*.o -o bin/$t;;
 tag-reference) beside $P toys/tag_reference.cpp -o bin/$t;;
esac; done
for j in $jobs; do wait $j || exit 1; done
