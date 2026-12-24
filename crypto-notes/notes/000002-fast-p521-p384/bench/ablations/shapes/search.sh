#!/bin/sh
# search.sh MACHINE: searches orders for the three kernels on this core, from the stored ones, for the same time each, and
# writes orders/MACHINE.txt. Fifteen minutes on two cores. PACE=1 where the routine runs with fences (Sapphire Rapids).
set -eu
H=$(cd "$(dirname "$0")" && pwd); O=${OUT:-$H/../../build/ablations/shapes}-search; mkdir -p $O $H/orders; O=$(cd $O && pwd)
cd $H/../../../code/small
ARCH=x86_64 ONLY='^times384[adp]' python3 tools/order/prepare.py $O
for p in plane double add; do
    grep "^times384$p " gen/orders.txt > $O/times384$p.best
    python3 tools/order/climb.py $O 3 100 times384$p:${PACE:-0}:2
done
cat $O/times384*.best > $H/orders/$1.txt
