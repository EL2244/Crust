#!/bin/bash
# build.sh [port] : builds every program into bin/. Default: AVX-512 with GFNI and VPCLMULQDQ; port: AVX2 and PCLMULQDQ
# The sources read field elements and hash states through pointers of other types, so they need -fno-strict-aliasing.
# -fno-aggressive-loop-optimizations stops GCC from inferring loop bounds from declared array sizes. Warnings are off.
set -e; cd "$(dirname "$0")"; mkdir -p bin
A="-march=native -mprefer-vector-width=512"; [ "$1" != port ] || A="-DPORT -march=x86-64-v3 -mpclmul"
O="-std=gnu++17 -O3 -fno-strict-aliasing -fno-aggressive-loop-optimizations -fopenmp -w -Wno-narrowing -Wno-psabi $A"
for p in reference fast; do
  g++ $O -DROWS4096 -Ichild/common -Ichild/$p child/common/child.cpp -o bin/child-$p-4096
  g++ $O -Ichild/common -Ichild/$p child/common/child.cpp -o bin/child-$p-16384
done
X="-std=gnu++17 -O2 -fno-strict-aliasing -fno-aggressive-loop-optimizations -fopenmp -w -Wno-psabi -DEXTRACT -DPORT -mavx2 -mpclmul -mbmi2 -Ichild/common -Ichild/reference"
g++ $X -DROWS4096 child/common/child.cpp -o bin/extract-4096
g++ $X child/common/child.cpp -o bin/extract-16384
g++ $O -DROWS4096 -Ichild/common -Ichild/reference files/service.cpp files/service_child.cpp -o bin/service
for p in stream_test close_epoch; do g++ $O files/$p.cpp -o bin/$p; done
g++ $O -Ifiles streaming/wallet_test.cpp files/server.cpp -o bin/wallet_test
clang -O3 -w $A -c reads/checked.c -o bin/checked.o
clang -O3 -w $A reads/server_rates.c -o bin/server_rates -lm -lpthread
clang -O3 -ffp-contract=off -w $A -c ../../shared/private-read/read.c -o bin/read.o
g++ $O -Ifiles reads/reads_test.cpp reads/default.cpp files/server.cpp bin/checked.o bin/read.o -lm -lpthread -o bin/reads_test
