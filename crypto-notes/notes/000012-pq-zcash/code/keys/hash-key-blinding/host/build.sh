#!/bin/bash
# build.sh : bin/rowtool, host, seal, and plans for the two ledgers. Needs AVX-512 with GFNI and VPCLMULQDQ.
set -e; cd "$(dirname "$0")"; mkdir -p bin; S=../../../shared; T=../../../systems/tower-specification/circuits
C="gcc -O3 -march=native -fno-strict-aliasing -w -I$S/binary-kernels -I$S/flat-proof"
$C rowtool.c -o bin/rowtool; $C -shared -fPIC -Wl,-Bsymbolic row_api.c -o bin/row_api.so
$C -c row_api.c -o bin/row_api.o; $C -c $S/wallet-proof/keccak8.c -o bin/keccak8.o; $C -c $T/witness.c -o bin/witness.o
g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -w -I$S/wallet-proof -I$T host.cpp bin/{row_api,keccak8,witness}.o -o bin/host
$C -fopenmp $S/masked-seal/main.c -o bin/seal
cd plans; export RUSTFLAGS="-C target-cpu=native"
cargo build --release -q; cp target/release/plans ../bin/plans
cargo build --release -q --features graded --target-dir target/graded; cp target/graded/release/plans ../bin/plans-graded
