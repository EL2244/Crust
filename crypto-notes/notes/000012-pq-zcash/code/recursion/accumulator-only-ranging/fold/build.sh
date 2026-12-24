#!/bin/sh
# MODE and NSET choose the shape of a step (see ../README.md). LIMB is the number of limbs in the commitment's floating-point FFT.
# NFQ and NKB are the numbers of fresh range-checked and binary columns.
# FLAGS=-DIFMA runs rounds of the range check's sumcheck with AVX-512 integer instructions in place of floating point.
set -e
cd "$(dirname "$0")"
P="-O3 -march=native -DQQ=68719476389ULL -DNR=2 -DLOGN=11 -DKAPPA=8 -DB1=8 -DB2=8 -DN1=12 -DN2=12 -DARITY=2 -DNFQ=${NFQ:-3} -DNKB=${NKB:-17} -DNIT=36"
g++ $P $FLAGS -DLIMB=${LIMB:-1} -DMODE=${MODE:-2} -DNSET=${NSET:-3} fold.cpp -o fold
g++ -O3 -march=native product_tree.cpp -o product_tree
