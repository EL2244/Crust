#!/bin/bash
# bash build.sh [two|four]: the node with two or four children; programs go to bin/two or bin/four
cd "$(dirname "$0")"; N=${1:-two}; mkdir -p bin/$N
[ -f gate/libgate.a ] || bash gate/build.sh || exit 1
if [ $N = four ]; then SB=2; C="layout join_cheats"; else SB=1; C="dump_index plain_verifier"; fi
ID=0x$(cat node/*.h | sha256sum | cut -c1-15)
for f in node/bench node/queries node/tests checks/coin_calls checks/list_cheats $(for c in $C; do echo checks/$c; done); do
  ${CXX:-g++} -O3 -march=native -DSB=$SB -DSRCID=$ID -I. -Inode -std=c++17 -fno-strict-aliasing -w -pthread $f.cpp gate/libgate.a -o bin/$N/$(basename $f) & jobs="$jobs $!"
done; for j in $jobs; do wait $j || exit 1; done
# the merge without GFNI or AVX-512
[ $N = four ] || ${CXX:-g++} -O3 -mavx2 -mpclmul -DPORTABLE -DSB=1 -DSRCID=$ID -I. -Inode -std=c++17 -fno-strict-aliasing -w -pthread node/bench.cpp gate/libgate.a -o bin/two/bench_portable
