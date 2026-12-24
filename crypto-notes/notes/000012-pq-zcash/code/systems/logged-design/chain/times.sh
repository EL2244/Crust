# times.sh [avx2] : sizes, one-core times and memory of the group, approval and merge proofs, and the close of an epoch.
# Build first with KS="128 256 512" bash build.sh, or for avx2 with AVX2=1 KS="128 256 512" bash build.sh. Run it pinned to one idle core; J processes make the 910 payments that are merged. The avx2 run is shorter, and for the second stage.
cd "$(dirname "$0")"; H=$PWD; ulimit -s 262144; export THR=1
[ "$1" ] && export FEW=1 LD=$H/build/avx2 CACHE=$H/build/avx2/cache ARCH="-march=x86-64-v3 -maes -mpclmul -flax-vector-conversions -include $H/avx2.h"
[ -d "${LD:-$H/build}" ] || { echo "run build.sh first" >&2; exit 1; }
echo "processor:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2); build: ${1:-AVX-512 with GFNI}"
for s in M ${FEW:-Q}; do [ $s = 1 ] || for k in 128 256 512; do python3 times.py proofs $s $k; done; done
[ "$FEW" ] || for s in M Q; do (mkdir -p build/demo$1$s; cd "build/demo$1$s" || exit; [ -d d ] || bash $H/payment/data.sh $s || exit 1; . $H/payment/config.sh $s
  for k in 128 256 512; do [ -f demo$k ] || g++ $F -DTEST -DBLD=SRC $I -DKS=$k $H/payment/circuit.cpp $H/payment/demo.cpp -o demo$k || exit 1
    echo "stage $([ $s = M ] && echo 2 || echo 1), K $k: peak memory of the group prover, MB $(/usr/bin/time -f %M ./demo$k 3 d/k$k.stm d/k$k.wit 2>&1 | tail -1 | awk '{printf "%.0f", $1*1024/1e6}')"; done) || exit 1; done
THR=${J:-1} python3 times.py cache M 256; python3 times.py merging M 256
python3 era_close.py 60000000 | tail -1 | sed 's/.*| close M/closing an epoch of 60 million nullifiers: stage 2/; s/ Q / | stage 1 /; s/ | zl.*//'
