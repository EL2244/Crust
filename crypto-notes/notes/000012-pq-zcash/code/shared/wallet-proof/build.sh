#!/bin/bash
# build.sh [out] : prove, verify, emit, check and test for this machine; prove-avx2, prove-sse and prove-plain give the same records on smaller
# instruction sets; prove-taint runs under Valgrind. The digest of the sources enters the prover's draws.
set -e; cd "$(dirname "$0")"; O=$(realpath -m "${1:-bin}"); mkdir -p "$O"
id=$(cat *.h *.c *.cpp | sha256sum | sed 's/\(.\{16\}\)\(.\{16\}\)\(.\{16\}\)\(.\{16\}\).*/0x\1,0x\2,0x\3,0x\4/')
X="g++ -std=c++20 -O3 -fno-strict-aliasing -Wno-psabi -Wno-ignored-attributes -DWALLET_CODE_DIGEST=$id"
gcc -O3 -march=native -w -c keccak8.c -o "$O/keccak8.o"
for p in prove verify emit check test; do $X -march=native $p.cpp "$O/keccak8.o" -o "$O/$p" & pids="$pids $!"; done
$X -march=native -fopenmp prove.cpp "$O/keccak8.o" -o "$O/prove-threads" & pids="$pids $!"
$X -march=native -DWALLET_PLAIN prove.cpp -o "$O/prove-plain" & pids="$pids $!"
if [ "$(uname -m)" = x86_64 ]; then
  $X -march=haswell prove.cpp -o "$O/prove-avx2" & pids="$pids $!"; $X -msse4.2 -mpclmul -mpopcnt prove.cpp -o "$O/prove-sse" & pids="$pids $!"
  [ ! -e /usr/include/valgrind/memcheck.h ] || $X -march=haswell -g -DWALLET_TAINT prove.cpp -o "$O/prove-taint" & pids="$pids $!"
fi
for q in $pids; do wait $q; done
