#!/bin/bash
# ledger with pins, plain memos: real against ideal; then mutants of the scheme, cuts of the leak and cuts of the halting rule. usage: pins.sh > pins.out
# ../../README.md explains the options
export PYTHONHASHSEED=0
r(){ led=$1; form=$2; shift 2; LED=$led FORM=$form python3 run.py "$@" j=${J:-2}; }
p(){ r pins plain "$@" var=plainF off=plainF; }
p 600 steps=240 halt=1 s0=1000
p 300 steps=200 halt=1 uns=1 s0=2000
p 200 steps=240 halt=1 mut=nozid s0=3000
for m in akclear padconstN rvisrc xorfee pvtv kxN Done rvconst thconst cknozid fill0 padconst r0const noint nobl; do p 60 steps=200 mut=$m; done
for d in zid r.zid o.chg out.note chg.note in.note; do p 60 steps=200 drop=$d; done
for u in show name dev leaf rcm rspend; do p 100 steps=200 halt=1 uns=1,$u; done
# scripts aimed at the two clauses that random scripts do not reach: with the whole rule, then without the clause
p 100 steps=120 halt=1 uns=1 opt=nonleaf
p 100 steps=120 halt=1 uns=1,leaf opt=nonleaf
p 100 steps=120 halt=1 uns=1 opt=respend
p 100 steps=120 halt=1 uns=1,rspend opt=respend
