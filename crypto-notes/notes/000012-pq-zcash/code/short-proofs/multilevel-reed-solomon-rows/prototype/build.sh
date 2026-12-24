#!/bin/bash
# build.sh DIR : builds DIR/folds, the history proof, DIR/seeds, the same proof with this folder's commitment, and DIR/commit_time.
# Needs AVX-512 with GFNI and VPCLMULQDQ. The folds' search for a certificate is widened, since tighter shapes need higher multiplicities.
set -e; [ -n "$1" ] || { echo "usage: build.sh DIR" >&2; exit 2; }
cd "$(dirname "$0")"; C=../../../sets/pruned-epoch-nonspend/child; mkdir -p "$1"/f "$1"/s
O="-std=gnu++17 -O3 -fno-strict-aliasing -fno-aggressive-loop-optimizations -fopenmp -w -Wno-narrowing -Wno-psabi -march=native -mprefer-vector-width=512 -DROWS4096"
cp $C/common/* $C/reference/* "$1"/f; cp "$1"/f/* "$1"/s
sed -i 's/M < 40 /M < 400 /' "$1"/f/commit.h; cmp -s "$1"/f/commit.h "$1"/s/commit.h && { echo "commit.h did not take its edit" >&2; exit 1; }
mv "$1"/s/commit.h "$1"/s/fold_commit.h; mv "$1"/s/commit_verifier.h "$1"/s/fold_verifier.h
sed -i 's/k < 13;/k < 18;/' "$1"/s/negatives.h; cmp -s "$1"/f/negatives.h "$1"/s/negatives.h && { echo "negatives.h did not take its edit" >&2; exit 1; }  # five more planted faults
cp commit.h ring_switch.h commit_verifier.h "$1"/s
g++ $O "$1"/f/child.cpp -o "$1"/folds & P1=$!
g++ $O -I"$1"/f commit_time.cpp -o "$1"/commit_time & P2=$!
g++ $O "$1"/s/child.cpp -o "$1"/seeds || exit 1; wait $P1 || exit 1; wait $P2 || exit 1
