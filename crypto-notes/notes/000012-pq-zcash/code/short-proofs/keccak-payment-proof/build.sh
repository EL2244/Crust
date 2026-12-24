#!/bin/sh
# builds into $1 (default bin); needs clang and AVX-512 with GFNI, VAES, VPCLMULQDQ
set -e; cd "$(dirname "$0")"; B=${1:-bin}; mkdir -p $B
F="-O3 -march=native -fno-integrated-as -w"; C="clang $F -Wno-error=incompatible-pointer-types -Wno-error=int-conversion"
F="$F -DBUILD=\"$(cat proof/* columns/* ../../shared/simd/primitives.h | sha256sum | cut -c1-64)\""
for f in commit verify hash hash_scalar; do $C -c columns/$f.c -o $B/$f.o; $C -DZKT -c columns/$f.c -o $B/$f.z.o; done
$C -DZKT -c columns/view.c -o $B/view.z.o
O="$B/commit.o $B/verify.o $B/hash.o $B/hash_scalar.o"; Z="$B/verify.z.o $B/hash.z.o $B/hash_scalar.z.o"
clang++ $F -std=c++17 proof/main.cpp $O -o $B/proof
clang++ $F -std=c++17 -DVBITS=3 proof/main.cpp $O -o $B/narrow
clang++ $F -std=c++17 -DADV proof/main.cpp $O -o $B/cheater
clang++ $F -std=c++17 -DZKT proof/main.cpp $B/view.z.o $Z -o $B/rank
$C columns/test.c $O -lm -o $B/columns
$C -DZKT columns/test.c $B/commit.z.o $Z -lm -o $B/columns_rank
$C columns/hash_test.c $B/hash.o $B/hash_scalar.o -o $B/hash_test
