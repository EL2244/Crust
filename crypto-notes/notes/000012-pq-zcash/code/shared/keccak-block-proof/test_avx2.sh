#!/bin/bash
# test_avx2.sh DIR : the build without AVX-512 and GFNI must give the same proofs as the other, on simulated records, and must refuse the same faults
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; cd "$1" || exit; ulimit -s 262144; export OMP_STACKSIZE=64M
for s in base middle w a; do sh $here/build.sh $s $s 2> /dev/null || exit 1; AVX2=1 sh $here/build.sh $s $s-avx2 2> /dev/null || exit 1; $s/program 21 $s/21 > /dev/null; $s/simulate 21 24 $s/21.rec > /dev/null; done
base/program 17 base/17 > /dev/null; base/simulate 17 20 base/17.rec > /dev/null
same() { s=$1 e=$2; shift 2; PROOF=a.bin $s/block $e -- "$@" > /dev/null 2>&1; PROOF=b.bin $s-avx2/block $e -- "$@" 2> /dev/null | grep ^entry; cmp -s a.bin b.bin && echo "  equal" || echo "  DIFFERENT"; }
for x in "base base-16" "base cube-16" "base mult-16" "middle middle-16" "w w-16" "w R-72411-16" "a R-61337-16"; do set -- $x; same $1 $2 $1/21 $1/21.rec 15; done
same w w-32 w/21 w/21.rec 24; same base base-128/4 base/21 base/21.rec 24 base/17 base/17.rec 20
w-avx2/block w-16 faults 100 -- w/21 w/21.rec 16 2> /dev/null; w-avx2/block R-72411-16 faults 100 -- w/21 w/21.rec 16 2> /dev/null
echo "instructions of AVX-512 or GFNI: $(objdump -d base-avx2/block w-avx2/block a-avx2/block | grep -c 'zmm\|gf2p8\|vpclmul.*ymm')"
