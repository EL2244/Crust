#!/bin/sh
# Builds and times the two kernels: three runs alone, or one job on each allowed core at once (choose the cores with taskset).
cd "$(dirname "$0")"; T=$(mktemp -d) || exit
gcc -O2 -march=native -o $T/layer layer_kernel.c || exit 1; gcc -O2 -march=native -o $T/sha sha_unit.c || exit 1
N=$(nproc); $T/layer 2 8 && $T/sha || exit 1
for P in "layer 3 15 time" "sha time"; do
  for R in 1 2 3; do for J in $(seq $N); do $T/$P | grep '^ns' & done; wait; done | sort -t' ' -k1 > $T/out
  awk -v n=$N '{v=$0; sub(/ \(.*/,"",v); k=split(v,f," "); print f[k], $0}' $T/out | sort -n | awk -v n=$N '{l[NR]=$0} END {s=l[int((NR+1)/2)]; sub(/^[^ ]* /,"",s); sub(/ \(.*/,"",s); print "jobs " n ", median: " s}'
done
rm -r "$T"
