# test_items.sh : full items at four capacities in both stages, then the groups of the scripted suite (after ../build.sh with KS="64 128 256 512")
cd "$(dirname "$0")" || exit 1; D=../build/items; mkdir -p $D; ulimit -s 262144; set -o pipefail
g++ -std=c++17 -O2 ${ARCH:--march=native} -w test_items.cpp -o $D/test -pthread || exit 1
for p in Q M; do for k in 64 128 256 512; do python3 dump_items.py $p $k $D/$p$k || exit 1; echo stage $p; $D/test $D/$p$k || exit 1; done; done
for p in Q M; do python3 dump_items.py $p 64 $D/suite$p relation validator honest || exit 1; echo suite, stage $p; $D/test $D/suite$p 2 | tail -n +3 || exit 1; done
