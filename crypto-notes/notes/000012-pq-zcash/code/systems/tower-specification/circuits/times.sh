#!/bin/bash
# times.sh WORK : after run.sh, the times of proving V0 on three instruction sets, and of filling tables. Run it on one idle core.
cd "$1" || exit 1
[ -x wallet/prove ] && [ -x fill ] || { echo "run make.sh and run.sh first" >&2; exit 1; }
grep -m1 'model name' /proc/cpuinfo | cut -d: -f2
for p in prove prove-avx2 prove-sse; do echo V0 $p $(wallet/$p V0.circ 0,20,10,1,76,703,15,8 V0.tab 32 V0.rec | tail -1 | cut -d';' -f1); done
echo S $(./fill S.wit S.tab pay/s.vars pay/s.sig:2 2>&1 > /dev/null)
echo V $(./fill V.wit V.tab pay/v.vars pay/child.vars 2>&1 > /dev/null)
echo V0 $(./fill V0.wit V0.tab pay/v.vars 2>&1 > /dev/null)
