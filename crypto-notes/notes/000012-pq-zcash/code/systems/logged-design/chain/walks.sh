# walks.sh : walks, and (stub mode) their controls
cd "$(dirname "$0")"; mkdir -p build/log; ulimit -s 262144; o=build/log/walks$REAL
[ -f "${LD:-build/lib}/libhash.so" ] || { echo "run build.sh first" >&2; exit 1; }
if [ "$(echo $REAL | tr -d a)" ]; then export RUNS=2 STEPS=170; for s in 1 11; do SEED=$s python3 walks.py > $o-M$s.out 2>&1 & SEED=$s BR=0:Q:64,14:M:64 python3 walks.py > $o-QM$s.out 2>&1; wait; done; grep -h -v "no event" $o-*M*.out; exit; fi
RUNS=30 python3 walks.py > $o-M.out 2>&1 & BR=0:Q:64,18:M:64 RUNS=30 python3 walks.py > $o-QM.out 2>&1 & RUNS=40 DEL=r.sm,r.vout,r.dv,r.vin,r.path,r.cm0,r.cm1,r.lo,r.hi,r.top,r.fee,r.lm,r.end,r.new,r.R,r.seat,t.a,t.y0,s.ap,vcover.ap,vcover.all,vname.0,vname.1,vname.blk,vname.file,vanchor.life,vseal,vsum.cb,tr.once,tr.aw,tr.a0,tr.sig,tr.ripe,k.M python3 walks.py > $o-del.out 2>&1; wait
grep -h -v "no event" $o-M.out $o-QM.out; echo controls that bite $(grep -c "events 1" $o-del.out), idle: $(grep "events 0" $o-del.out | cut -d' ' -f4)
