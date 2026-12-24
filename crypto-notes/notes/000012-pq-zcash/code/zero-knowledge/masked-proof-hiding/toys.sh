#!/bin/sh
# usage: toys.sh [leaf|top|prefixes]; with no argument all three. JOBS runs go side by side (default 8), and print in order
T=$(mktemp -d) || exit
for part in ${1:-leaf top prefixes}; do case $part in
leaf) for m in '' star zero idle ring slack pad p32 m low U0 lowp reuse deadring 't>Z' min slackmin p32min L LU0 Llowp; do echo leaf_toy.py 1 $m; done
  for s in 2 3; do echo leaf_toy.py $s; echo leaf_toy.py $s star; done;;
top) for m in '' star zero R A M min Mmin pair pad1 rab repad Ppad Pdata reuse z0 z1 deadT2 deadT3; do echo top_toy.py 1 $m; done
  for s in 2 3; do echo top_toy.py $s; echo top_toy.py $s star; done;;
prefixes) for m in none star sg0 eta1 pinL nu0 T1 z0 deadT3; do echo top_prefixes.py 1 $m; done;;
esac; done | nl -n rz | xargs -L 1 -P ${JOBS:-8} sh -c 'python3 "$@" > '$T'/$0'
cat $T/*; rm -r "$T"
