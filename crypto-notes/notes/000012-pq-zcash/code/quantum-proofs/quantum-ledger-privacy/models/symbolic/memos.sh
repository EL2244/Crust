#!/bin/bash
# memos bound to their payment, on the three ledgers: real against ideal; controls, mutants and cuts. usage: memos.sh > memos.out
# options longkey (long signer keys), throwm (throwaway keys under hk); a mutant named Xconst holds the value X constant
export PYTHONHASHSEED=0
r(){ led=$1; form=$2; shift 2; LED=$led FORM=$form python3 run.py "$@" j=${J:-2}; }
for led in base key pins; do r $led seed 150 steps=200 halt=1 s0=1000; r $led seed 150 steps=200 halt=1 uns=1 s0=2000; done
r base seed 100 steps=200 halt=1 uns=1 opt=noluck var=nochg off=nopad drop=o.chg s0=3000
r key seed 100 steps=200 halt=1 mut=longkey s0=4000
r key seed 100 steps=200 halt=1 mut=longkey,throwm s0=5000
# plain memos, against the plain functionality and against this one
r base plain 100 steps=200 halt=1 var=plainF off=plainF
for led in base key pins; do r $led plain 150 steps=200 halt=1; done
# mutants and cuts
for m in noa noj noek tellns nsconst nolm; do r base seed 80 steps=200 mut=$m; done
for u in twreal twid twcap twchg trial; do r base seed 80 steps=200 halt=1 uns=1,$u; done
r base seed 80 steps=200 off=keep
r base seed 80 steps=200 var=nochg
for m in keplan keconst nonu keconst,nonu kek kenu keyclear longkey,keyclear; do r key seed 60 steps=200 mut=$m; done
r base seed 80 steps=200 halt=1 uns=1 opt=guess
r base seed 80 steps=200 halt=1 uns=1,trial opt=guess
r base seed 100 steps=200 halt=1 uns=1,twchg opt=noluck var=nochg off=nopad drop=o.chg
