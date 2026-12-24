#!/bin/bash
# build.sh [target..] : binaries go to bin/. Needs AVX-512 with GFNI and VPCLMULQDQ.
# terminal: one-block Keccak calls; terminal-sponge: multi-block SHAKE128; terminal-twelve: twelve rounds; terminal-twelve-128: the same, with 128 bits a round; terminal-toy: uncertified toy shapes; terminal-nochild: certified shapes on a program with no child; terminal-avx2, terminal-avx2-gfni: check proofs on AVX2, without and with 256-bit GFNI and VPCLMULQDQ; suffix -hooks: checks can be deleted
cd "$(dirname "$0")"; mkdir -p bin/o; S=../../shared; N=$S/proof-node
A="${OPT:--O3} -march=native -fopenmp -fno-strict-aliasing -w"; P="g++ $A -std=c++17"
beside() { "$@" & jobs="$jobs $!"; }   # the programs are compiled side by side, after the objects that they share
lib() { d=$1; n=$2; w=$3; shift 3; for f; do gcc $A -mprefer-vector-width=512 -DNW=$w -DFB0=1 $E -I$d -I$N/batch -I$N/common -c $f -o bin/o/$n.$(basename $f .c).o || exit 1; done; }
join() { ld -r bin/o/$1.*.o -o bin/o/$1.x && objcopy -w --keep-global-symbol="$2" bin/o/$1.x; }
top() { [ -f bin/o/top.x ] || { E="-DFORM=3 -include inner-top/noenv.h" lib inner-top top 6 inner-top/top_join.c $N/batch/{blake3,interpreter,commit,tables}.c $N/common/blake3_batch.c; join top 'nt_*'; }; }
ranked() { [ -f bin/o/ranked$1.x ] || { E="-DFORM=2 ${1:+-DHOOKS}" lib ranked ranked$1 6 ranked/ranked_join.c $N/batch/*.c $N/common/blake3_batch.c; join ranked$1 'nx_*'; }; }
hooks() { [ ${1%-hooks} = $1 ] || echo -hooks; }
batch() { [ -f bin/o/batch.formats.o ] || lib $N/batch batch 2 $N/batch/{blake3,commit,formats}.c; }
term() { h=$(hooks $1); top; ranked $h; beside $P $2 -Iterminal -I$S/terminal-layers -I$S/terminal-common terminal/terminal.cpp bin/o/{top,ranked$h}.x -o bin/$1; }
# the parts that a verifier runs are compiled for AVX2, and the rest of the two libraries is taken as it is
avx2() { top; ranked; V="-march=haswell -mpclmul -msha -Wno-psabi $2 -include $S/terminal-common/avx2.h"; cd bin/o || exit; for f in top.*.o ranked.*.o; do cp $f $1-$f; done; cd ../..
 E="$V -DFORM=3 -include inner-top/noenv.h" lib inner-top $1-top 6 inner-top/top_join.c $N/batch/{blake3,tables}.c; join $1-top 'nt_*'
 E="$V -DFORM=2" lib ranked $1-ranked 6 ranked/ranked_join.c $N/batch/{blake3,tables}.c; join $1-ranked 'nx_*'
 beside $P $V -Iterminal -I$S/terminal-layers -I$S/terminal-common terminal/terminal.cpp bin/o/$1-{top,ranked}.x -o bin/$1; }
comp() { o=$1; w=$2; d=$3; shift 3; beside $P -O1 -fpermissive -DPROG_EMAP -DNW=$w -DFB0=1 $([ ${o%-hooks} = $o ] || echo -DHOOKS) -I$d -I$N/batch -I$N/common "$@" -o bin/$o; }
for t in ${@:-terminal terminal-toy terminal-toy-hooks compile-batch compile-batch-hooks compile-top compile-ranked compile-seal check-program check-seal-import check-seal-key master-table}; do case $t in
 terminal) term $t;; terminal-hooks) term $t -DHOOKS;; terminal-avx2) avx2 $t;; terminal-avx2-gfni) avx2 $t "-mgfni -mvpclmulqdq";; terminal-sponge) term $t -DSPG;; terminal-toy) term $t -DTOY;; terminal-toy-hooks) term $t "-DTOY -DHOOKS";; terminal-nochild) term $t -DNO_CHILD;;
 terminal-twelve) term $t -DKR=12;; terminal-twelve-128) term $t "-DKR=12 -DLAM=128";;
 compile-batch*) batch; comp $t 2 $N/batch $S/terminal-common/compile_batch.cc bin/o/batch.*.o;;
 compile-top*) top; comp $t 6 inner-top -DFORM=3 inner-top/compile_top.cc bin/o/top.blake3.o;;
 compile-ranked*) h=$(hooks $t); ranked $h; comp $t 6 ranked -DFORM=2 ranked/compile_ranked.cc bin/o/ranked$h.{blake3,commit,formats}.o;;
 compile-seal*) batch; comp $t 2 $N/batch cycle/compile_seal.cc bin/o/batch.*.o;;
 sample-length) g++ -O2 -w -std=c++17 -fopenmp -I$S/terminal-common lengths/sample_length.cpp -o bin/$t;;
 print-hashes) beside $P -Iterminal -I$S/terminal-layers -I$S/terminal-common hashes/print_hashes.cc -o bin/$t;;
 check-program) beside $P tower/check_program.cc -o bin/$t;;
 check-seal-import) beside $P cycle/check_seal_import.cc -o bin/$t;;
 master-table) beside $P -Iterminal -I$S/terminal-layers -I$S/terminal-common recursive-design/master_table.cc -o bin/$t;;
 check-seal-key) ranked; beside $P -Iterminal -I$S/terminal-layers -I$S/terminal-common cycle/check_seal_key.cc bin/o/ranked.x -o bin/$t;;
esac; done
for j in $jobs; do wait $j || exit 1; done
