#!/bin/bash
# usage: run.sh [name]. Builds the three programs against the prototype and writes NAME.out for each (or the one named).
# First run "bash build.sh two" in the prototype's folder. types needs 2 GB of memory.
cd "$(dirname "$0")"; ulimit -s unlimited
N=${PROTOTYPE:-../../../recursion/low-degree-oracle-pcd}; N=$(cd "$N" && pwd); mkdir -p bin; cd bin || exit
# the index is written afresh and moved into place whole, so that runs side by side do not read a part of it
d=$(mktemp -d -p .) || exit; (cd "$d" || exit; $N/bin/two/dump_index 11) && mv "$d/index.bin" . && rmdir $d || exit 1
for f in ${1:-recursion types verifiers}; do
  ${CXX:-g++} -O2 -march=native -DSB=1 -I$N -I$N/node -std=c++20 -fno-strict-aliasing -w -pthread ../$f.cpp $N/gate/libgate.a -o $f || exit 1
  case $f in
    recursion) ./recursion index.bin;;
    types)     ./types 2;;
    verifiers) ./verifiers . 8
               echo "plain_verifier on these strings (2 grinding, 4 paths, 8 f(Z), 16 Psi(T), 32 address, 64 last equation):"
               $N/bin/two/plain_verifier 11 solved?.bin unsolved?.bin | grep result | sed 's/ (.*//';;
  esac > ../$f.out || exit 1
done
