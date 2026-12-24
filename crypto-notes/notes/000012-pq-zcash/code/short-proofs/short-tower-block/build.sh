#!/bin/bash
# build.sh [target..] : binaries go to bin/. All but verify-portable need AVX-512 with GFNI and VPCLMULQDQ.
# block-proof: prover and verifier; tests, forge: cheats, masks, traces; compile-client (suffix -hooks: checks can be deleted);
# verify-portable: the verifier for SSE4.1 with PCLMULQDQ
set -e; cd "$(dirname "$0")"; mkdir -p bin/o; N=../../shared/proof-node
SOURCES=$(python3 ../../systems/proof-tower-machine-checks/image/pack.py sources /dev/null)
W="-O3 -fopenmp -fno-strict-aliasing -w -DFB0=1 -DSOURCES=\"$SOURCES\" -I. -I$N/batch -I$N/common"
A="$W -march=native -mprefer-vector-width=512"
ID=$( (cat *.[ch] $N/batch/*.[ch] $N/common/*.[ch] ../../shared/binary-kernels/*.h; echo $A; gcc --version) | sha256sum | cut -c1-64)
V="oracle.c verify.c load.c $N/batch/tables.c $N/batch/blake3.c"
P="transcript.c prove.c $N/batch/interpreter.c $N/batch/commit.c $N/common/blake3_batch.c"
objects() { [ -z "$done" ] || return 0; done=1; for f in $V $P; do gcc $A -DFORM=4 -DNW=6 -DCODE_ID=\"$ID\" -c $f -o bin/o/$(basename $f .c).o & pids="$pids $!"; done; for q in $pids; do wait $q; done; }
O() { for f in $V $P; do echo bin/o/$(basename $f .c).o; done; }
for t in ${@:-block-proof tests forge compile-client compile-client-hooks verify-portable}; do case $t in
 block-proof) objects; gcc $A -DFORM=4 -DNW=6 main.c $(O) -lm -o bin/$t;;
 tests) objects; gcc $A -DFORM=4 -DNW=6 -DNO_MAIN main.c tests.c $(O) -lm -o bin/$t;;
 forge) objects; gcc $A -DFORM=4 -DNW=6 -DNO_MAIN main.c forge.c $(O | grep -v verify) -lm -o bin/$t;;
 compile-client*) for f in blake3 commit formats; do gcc $A -DFORM=1 -DNW=2 -c $N/batch/$f.c -o bin/o/batch.$f.o; done
   g++ $A -O1 -std=c++17 -fpermissive -DFORM=1 -DNW=2 -DPROG_EMAP -DFIN_TERMS=48 $([ $t = compile-client ] || echo -DHOOKS) compile_client.cc bin/o/batch.*.o -o bin/$t;;
 verify-portable) gcc $W -msse4.1 -mpclmul -DPORTABLE -DVERIFIER_ONLY -DFORM=4 -DNW=6 -Wno-psabi -ffunction-sections -Wl,--gc-sections -include portable.h main.c $V -lm -o bin/$t;;
esac; done
