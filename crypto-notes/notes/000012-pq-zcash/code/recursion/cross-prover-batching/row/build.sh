#!/bin/sh
# build.sh [dir [flags]]: needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. Default: TurboSHAKE256; -DHR=24: SHAKE256.
# It always passes -DGAPN, the full grinding of Section G.
cd "$(dirname "$0")" || exit 1; o=${1:-bin}; [ $# -gt 0 ] && shift; mkdir -p "$o" || exit 1
k=../../../shared/keccak-batch; c="gcc -O3 -fno-strict-aliasing -march=native -w -DNCALL=438 -DGAPN -I$k -I$k/../binary-kernels $*"
$c wallets.c $k/transcript.c -o "$o/wallets" &&
$c reuse.c $k/transcript.c -o "$o/reuse" &&
$c node.c $k/layers.c ../pcs.c $k/transcript.c -lm -o "$o/node" || exit 1
