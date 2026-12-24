#!/bin/sh
# Builds the wallets and the block proofs into bin/.
set -e
cd "$(dirname "$0")"; mkdir -p bin
F="-O3 -march=native -fno-integrated-as -Wno-shift-op-parentheses"
X="clang++ $F -std=c++17 -Wno-c++11-narrowing -c wallet/wallet.cpp"
w() { n=$1; o=$2; shift 2; clang $F -Wno-incompatible-pointer-types -Wno-int-conversion "$@" -c wallet/columns.c -o bin/$n.o; clang++ bin/$o bin/$n.o -o bin/$n -lm; }
b() { clang $F -Wno-incompatible-pointer-types -DWIDE=$2 -c block/block.c -o bin/block.o; clang++ bin/block.o bin/batch.o bin/$1.o -o bin/block_$1 -lm; }
$X -o bin/main.o
$X -DABSORB -o bin/main_absorb.o
$X -DABSORB -DBLOCK -o bin/batch.o
w blake_plain main.o -DKR=0
w turbo128_plain main.o -DKR=12
w turbo256 main_absorb.o -DKR=12 -DABSORB -DRT=17 -DDW=8
w turbo128 main_absorb.o -DKR=12 -DABSORB
w shake128 main_absorb.o -DKR=24 -DABSORB
b turbo256 1
b turbo128 0
b shake128 0
