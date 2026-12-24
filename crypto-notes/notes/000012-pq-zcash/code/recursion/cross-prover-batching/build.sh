#!/bin/sh
# build.sh [dir [flags]]: builds in dir, absolute or relative to this folder; needs AVX-512 with VBMI, GFNI and VPCLMULQDQ.
# Default: 12 rounds. 24 rounds: -DSR=24 -DHR=24 -DTQ=14 -DAR=4 -DDEP=6 -DSZ=4096 -DNL=9 -DG4=19
# -DMR=1: coins squeezed from the leaf hash, no stub. -DGAPN: uncapped fold grinding.
cd "$(dirname "$0")" || exit 1; o=${1:-bin}; [ $# -gt 0 ] && shift; mkdir -p "$o" || exit 1
k=../../shared/keccak-batch; c="gcc -O3 -fno-strict-aliasing -march=native -w -I$k -I$k/../binary-kernels $*"
$c $k/wallets.c $k/leaf.c $k/statement.c $k/transcript.c -o "$o/wallets" &&
$c node.c $k/leaf.c $k/statement.c $k/layers.c pcs.c $k/transcript.c -lm -o "$o/node" &&
$c leaf_flip.c $k/statement.c $k/transcript.c -o "$o/leaf_flip" &&
$c leaf_zk.c $k/statement.c $k/transcript.c -o "$o/leaf_zk" &&
$c statement_test.c $k/statement.c $k/transcript.c -o "$o/statement_test" &&
$c $k/layers_test.c $k/layers.c $k/transcript.c -o "$o/layers_test" &&
$c pcs_test.c $k/transcript.c -lm -o "$o/pcs_test" || exit 1
