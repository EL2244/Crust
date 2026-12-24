#!/bin/sh
cd "$(dirname "$0")" || exit 1
g++ -O3 -march=native -DQQ=68719476389ULL -DNR=2 -DLOGN=11 -DKAPPA=8 -DB1=8 -DB2=8 -DN1=12 -DN2=12 -DNFQ=3 -DNKB=16 -DLIMB=${LIMB:-1} -DNIT=12 fold.cpp -o fold
