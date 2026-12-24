#!/bin/sh
# all runs of Real against Ideal: sh run.sh > run.out
cd "$(dirname "$0")"; export PYTHONHASHSEED=0
q(){ led=$1; shift; LED=$led python3 run.py "$@" | sed -E 's/(mismatch [0-9]+).*/\1/'; }
echo "scheme intact"
q plain 200 steps=260 halt=1 s0=1000 opt=lie,nosy
q plain 50 steps=240 halt=1 s0=2000 opt=nosy
q key 50 steps=240 halt=1 s0=3000 opt=lie
echo "scheme intact, proofs unsound"
q plain 100 steps=200 halt=1 uns=1 s0=4000 opt=lie
q plain 25 steps=200 halt=1 uns=1 s0=5000 opt=nosy
q key 25 steps=200 halt=1 uns=1 s0=6000
echo "cuts: up to 100 scripts, to the first mismatch"
echo "scheme mutants"
for m in noa pad.noa rc.noa noj pad.noj rc.noj nolam sapk salb nodg nokem nomask mk.noa mk.noj ck.noa ck.noj etanopost etanor etanorec etanow rconst keyconst chkconst ppconst padconst recconst recone padnor coinnostr coinnoz nosalt onelb nozi nopostint nolent fill0 ordered cktr fileclear fileone kpclear kpany kpother; do q plain 100 first=1 steps=200 s0=7000 opt=lie,nosy mut=$m; done
echo "leak items dropped"
for d in acct kind lb saltlb d ch och tag pt post y.tr o.tr r.tr o.era onechg p.zi p.post row places reads; do q plain 100 first=1 steps=200 s0=7000 opt=lie,nosy drop=$d; done
echo "functionality clauses cut"
for c in nolist ordered tiplive tipplan tipcred trall nocopy noowner notrial nopair anyfee nonames nokp nokpopen nokps digfree; do q plain 100 first=1 steps=200 s0=7000 opt=lie,nosy cut=$c; done
echo "simulator tables off"
for o in keep rmap amap ordered kdeposit; do q plain 100 first=1 steps=200 s0=7000 off=$o; done
echo "halting events off"
for u in show name dev twreal twid twcap twchg rcm leaf rplan rspend; do q plain 100 first=1 steps=200 halt=1 uns=1,$u s0=8000; done
