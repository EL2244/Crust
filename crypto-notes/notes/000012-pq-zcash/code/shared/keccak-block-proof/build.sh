#!/bin/sh
# build.sh base|middle|w|pins|a|a-s0|SHAPE-WORD-WIDTH OUT : builds OUT/block and, except for set A, OUT/libblock.so, with the set's compiler of programs and its simulator of records; AVX2=1: without AVX-512 and GFNI; CHEATS=1: with the hooks of cheats.h
set -e; here=$(cd "$(dirname "$0")" && pwd); code=$here/../..; mkdir -p "$2"; out=$(cd "$2" && pwd)
case $1 in
base) set=$code/systems/flat-ledger-theorems/block-proof; flags=-DSET_BASE;;
middle) set=$code/systems/flat-ledger-theorems/block-proof; flags="-DSET_BASE -DMIDDLE";;
w) set=$code/quantum-proofs/quantum-ledger-reductions-set/toy-build/records; flags="-DROUTE=1 -DC_WD=59 -DC_OM=60 -DC_LK=1 -DC_KR=1 -DC_MM=1679 -DC_TQ=62";;
pins) set=$code/quantum-proofs/quantum-ledger-reductions-set/toy-build/records; flags="-DROUTE=2 -DC_WD=59 -DC_OM=60 -DC_LK=0 -DC_KR=0 -DC_MM=1679 -DC_TQ=62";;
a|a-s0) set=$code/short-proofs/shorter-proofs-priced/payment-build/records; flags="-DSET_A -DC_OM=60 -DMU=$([ $1 = a ] && echo 8 || echo 4) -idirafter $code/quantum-proofs/quantum-ledger-reductions-set/toy-build/records -I$set/..";;
*-*-*) six=$code/quantum-proofs/quantum-ledger-reductions-segments/six-round   # the six-round proof with the key or with pins, named as in releases.sh
  x=$(bash -c ". $six/config.sh $(echo $1 | tr - ' '); echo \$R \$RF"); set=${x%% *}; flags="-DSET_BASE ${x#* }";;
esac
[ "${BLAKE2B_CHAIN:-0}" = 0 ] || flags="$flags -DBLAKE2B_CHAIN"
[ -z "$AVX2" ] || ARCH="-march=x86-64-v3 -mpclmul" port="-flax-vector-conversions -Wno-psabi -fno-tree-reassoc -fno-stack-protector -include $here/portable.h"
arch=${ARCH:--march=native -mprefer-vector-width=512}; old="-O2 -w -fPIC -fno-strict-aliasing -fopenmp $arch $flags $FLAGS -I$set -I$set/../payment -I$code/shared/flat-oracles"
gcc $old -O3 -c $set/words.c -o $out/words.o
pids=; for f in program simulate check; do g++ -std=gnu++17 -fpermissive $old $set/$f.cpp $out/words.o -o $out/$f & pids="$pids $!"; done
new="-std=gnu++20 -O3 -fPIC -fno-semantic-interposition -fno-strict-aliasing -mno-vzeroupper -pthread -Wno-unused-result -Wno-ignored-attributes $arch $port $flags $FLAGS -I$here -I$code/systems/logged-design/chain/seal"
new="$new -DSET_PROGRAM=\"$set/program.h\" -DSET_WORDS=\"$set/words.h\" -DSET_DERIVE=\"$set/derive.h\""
[ -z "$CHEATS" ] || new="$new -include $here/cheats.h"
g++ $new $here/test_tables.cpp $out/words.o -fopenmp -o $out/test_tables & pids="$pids $!"
for f in main prove verify lists one_row_prover one_row_verifier; do g++ $new -c $here/$f.cpp -o $out/$f.o & pids="$pids $!"; done; for p in $pids; do wait $p || exit 1; done
g++ -pthread -fopenmp $FLAGS $out/main.o $out/prove.o $out/verify.o $out/lists.o $out/one_row_prover.o $out/one_row_verifier.o $out/words.o -o $out/block
case $1 in a*) ;; *) g++ $new -shared -fopenmp $here/library.cpp $out/prove.o $out/verify.o $out/lists.o $out/one_row_prover.o $out/one_row_verifier.o $out/words.o -o $out/libblock.so;; esac
