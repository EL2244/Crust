#!/bin/bash
# build.sh SRC
set -e; H=$(dirname $(realpath $0)); S=$1
$H/one.sh $S libsodium x86 clang22 -
$H/one.sh $S libsodium arm clang22 -
for b in graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3 znver2 znver1; do LTO=1 $H/one.sh $S libsodium-tuned.$b x86 clang22 "-O3 -march=$b -fomit-frame-pointer" --disable-ssp; done
# -mtune only: the SHA-3 extension code and SVE auto-vectorisation are slower on these cores
for b in neoverse-v2 neoverse-v1 neoverse-n1; do LTO=1 $H/one.sh $S libsodium-tuned.$b arm clang22 "-O3 -mtune=$b -fomit-frame-pointer" --disable-ssp; done
