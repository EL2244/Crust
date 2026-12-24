#!/bin/sh
# Random malicious scripts under mutants of the wallet and of the leak. Prints the number of mismatches; run.py also prints their kinds.
export PYTHONHASHSEED=0
count(){ sed -E 's/(mismatch [0-9]+) .*/\1/'; }
for m in leaf nom nobr noint ec1 etak r0const padconst srel kplan nuplan nobl noi nothrow fill0; do python3 run.py 100 steps=200 mut=$m | count; done
for d in acct roots y.fresh y.plan in.note out.note chg.note out.text o.tip o.chg list.y list.note job.num p.acct p.br p.bd p.fr p.num p.in p.out r.l r.roots r.fee r.bd r.fr; do python3 run.py 100 steps=200 drop=$d | count; done
