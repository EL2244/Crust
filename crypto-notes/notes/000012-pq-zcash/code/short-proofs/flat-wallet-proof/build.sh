#!/bin/bash
# build.sh one-tree|dials|three-trees|multiplier : prover, verifier, check, shape_search, lanes and the test builds prover_test, verifier_test -> bin/NAME/
# build.sh batch one-tree|dials|three-trees program : batch prover sized for a leaf program, with the bulk check, compile and check -> bin/batch/; bulk in place of batch builds the bulk check alone (or bin/$OUT/)
# Needs AVX-512 with GFNI and VPCLMULQDQ. The code digest in the prover's coins covers sources, flags and compiler.
set -e; case $1,$2 in one-tree,|dials,|three-trees,|multiplier,|batch,?*|bulk,?*) ;; *) echo "build.sh NAME | build.sh batch|bulk NAME program" >&2; exit 2;; esac
[ -z "$2" ] || PG=$(realpath -e "$3"); cd "$(dirname "$0")"; O=bin/${OUT:-$1}; mkdir -p $O; K=../../shared
F="-O3 -fopenmp -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w -Icommon -I$K/flat-proof -I$K/binary-kernels"; X="g++ -std=gnu++17 -fpermissive $F -DTH_HI=0xda7b3ea2b391b469ull -DTH_LO=0x8187d87b4f75eff8ull"
if [ $1 = batch -o $1 = bulk ]; then
  read a b < <(od -An -tu4 -N8 "$PG"); S="-DCHL=$(((a+63)/64)) -DNCALL=$((a+(b+11)/12)) -DHOOKS"; N=$K/proof-node/batch; G="-DFORM=1 -DFB0=1 -iquote $N -iquote $N/../common"
  for f in $N/commit $N/blake3 $N/formats batch/bridge; do gcc $F $G -DNW=2 -c $f.c -o $O/$(basename $f).o; done
  gcc -Ibatch $F $S -DNODE -c $K/keccak-batch/layers.c -o $O/layers.o; $X -c $2/codec.cpp -o $O/codec.o
  [ $2 != three-trees ] || S="-DTHREE_TREES -iquote $2 $S"
  $X $S batch/bulk.cpp $O/{commit,blake3,bridge,codec}.o -lm -o $O/bulk; [ $1 = batch ] || exit 0
  $X $S batch/prover.cpp $O/{layers,commit,blake3,bridge,codec}.o -lm -o $O/prover
  $X -O2 $G -DNW=2 batch/compile.cc $O/{commit,blake3,formats}.o -o $O/compile
  gcc $F $G -DNW=6 batch/check.c $N/*.c -lm -o $O/check; exit
fi
$X -O2 batch/lanes.cpp -o $O/lanes
if [ $1 = multiplier ]; then # the prover's kernels are those of one-tree; read from standard input, they take this folder's headers
  X="$X -iquote $1 -iquote one-tree"; C=0x$(cat $1/* one-tree/{prover.cpp,kernels.h} $K/flat-proof/*.h $K/binary-kernels/*.h | sha256sum | cut -c1-16)
  $X -DCODEID=$C -x c++ - -o $O/prover < one-tree/prover.cpp & p1=$!; $X -DHOOKS -DCODEID=0 -x c++ - -o $O/prover_test < one-tree/prover.cpp & p2=$!
  $X -O1 $1/verifier.cpp -o $O/verifier; $X -O1 -DHOOKS $1/verifier.cpp -o $O/verifier_test; $X $1/check.cpp -o $O/check; $X -O2 $1/shape_search.cpp -o $O/shape_search; wait $p1 || exit 1; wait $p2 || exit 1; exit
fi
id(){ (cat common/*.h $K/flat-proof/*.[ch] $K/binary-kernels/*.h $1/*.h $1/*.cpp; echo $X $2; g++ --version; g++ -march=native -Q --help=target) | sha256sum | sed 's/\(.\{16\}\)\(.\{16\}\)\(.\{16\}\)\(.\{16\}\).*/0x\1,0x\2,0x\3,0x\4/'; }
B=; P=$1/prover.cpp; [ $1 = three-trees ] && { B=$O/blake3.o; gcc $F -c $K/flat-proof/blake3.c -o $B; }
[ $1 = one-tree ] || P="-DCKLIB $P $1/check.cpp $1/codec.cpp $B"
$X -DCODEID=$(id $1) $P -o $O/prover & q1=$!; $X -DHOOKS -DCODEID=0 $P -o $O/prover_test & q2=$!
$X -O1 $1/verifier.cpp $B -o $O/verifier; $X -O1 -DHOOKS $1/verifier.cpp $B -o $O/verifier_test; $X $1/codec.cpp $1/check.cpp $B -o $O/check; $X -O2 $1/shape_search.cpp -o $O/shape_search
[ ! -f $1/extractor.cpp ] || $X -DHOOKS $1/extractor.cpp $B -o $O/extractor
[ $1 != three-trees ] || $X -DBENCH -DCODEID=$(id $1 seeded) $P -o $O/prover_seeded; wait $q1 || exit 1; wait $q2 || exit 1
