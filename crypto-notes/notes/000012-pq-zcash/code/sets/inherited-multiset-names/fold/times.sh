#!/bin/sh
# Prints times.out: the fold with one limb and with two.
cd "$(dirname "$0")" || exit 1
P="-O3 -march=native -DQQ=68719476389ULL -DNR=2 -DLOGN=11 -DKAPPA=8 -DB1=8 -DB2=8 -DN1=12 -DN2=12 -DNFQ=3 -DNKB=16 -DNIT=90"
for limbs in 1 2; do g++ $P -DLIMB=$limbs fold.cpp -o fold_t && echo "== lists, limbs $limbs" && TIMING=1 ./fold_t || exit 1; done
rm -f fold_t
