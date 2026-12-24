#!/bin/sh
# Openings of the retuned protocol J under bounds (j) and (j'), and of R and the retuned J for the sets of ../../systems/flat-parameter-set. Bytes exclude the front.
# The pairs below are (places at K = 256, rounded up to 1,024; error bits) for W with a tighter layout, A, U with keyed trees, and C. Each set appears twice: with SLH-DSA-128f, and with a hash-based signature of our own.
cd "$(dirname "$0")" && g++ -O2 -fopenmp -w opening.cpp -o opening || exit 1
rows=$({ for p in 72704 45056; do for o in reg=7 "reg=3 WD=24"; do echo $p 912 11.14,16.7,33.4 lists=1 $o; echo $p 80 1.28,1.92,3.81 lists=1 $o; done; done
  echo 72704 912 11.14,16.7,33.4 lists=1 reg=3 WD=20; echo 72704 80 1.28,1.92,3.81 lists=1 reg=3 WD=20
  for x in 67584,134 45056,134 58368,133 39936,133 55296,133 35840,133 55296,128 34816,128; do
    for o in lists=1 LO=2500; do echo ${x%,*} 912 11.14 $o LAM=${x#*,}; echo ${x%,*} 80 3.81 $o LAM=${x#*,}; done
  done
  for n in 384,5.44 512,5.44 640,11.14 768,11.14 1024,11.14; do echo 72704 ${n%,*} ${n#*,} lists=1; done
} | xargs -L1 -P${JOBS:-1} ./opening) || exit 1
echo "$rows" | LC_ALL=C sort
