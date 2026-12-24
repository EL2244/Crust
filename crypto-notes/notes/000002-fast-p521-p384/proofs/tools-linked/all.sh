#!/bin/bash
# all.sh NAME [PERCENT]: every run on this processor, with PERCENT (default 100) of the states and calls below; rewrites the rows NAME and NAME-* of results.txt.
# Exits 1 if a run shows a difference or does not end, or a control is missed. J processes run at once. NOCTL=1 leaves out the controls.
set -eo pipefail; cd "$(dirname "$0")"; . ./bases.sh; . ./cpus.sh; n=$1; ctl=$NOCTL; bad=0; p=${2:-100}; export J=${J:-8}; s() { echo $(( ($1 * p + 99) / 100 )); }
bash build.sh ..; bash lists.sh; rm -rf "out/${n:?}" "out/$n"-*
if [ $(uname -m) = aarch64 ]; then u=neon l=ha m=sa1 v=1; has sve2 || export NOSVE2=1
  bash run.sh $n 1 $(s 100000) $(s 2000); bash runl.sh $n sa 1 $(s 3000) 1; bash high.sh $n 1 $(s 10000) $(s 400)
  vl=$(( $(cat /proc/sys/abi/sve_default_vector_length 2> /dev/null || echo 0) * 8 ))
  (! has paca || export NOPAC=1; MORE=$more METHODS=$methods TAG=-nopac bash real.sh $n $cpus)
  ! has paca || { TAG=-pac bash real.sh $n $keys; PAC=1 TAG=-pac-open bash real.sh $n $keys; }
  export NOCTL=1
  bash runl.sh $n ha 1 $(s 600)
  [ $vl = 0 ] || bash runl.sh $n hs 1 $(s 3000) $vl
else u=ifma l=lx m=sx1 v=0
  has avx512ifma || export NO512=1
  bash run.sh $n 1 $(s 20000) $(s 300); U=avx2 bash run.sh $n-avx2 1 $(s 20000) $(s 300); bash runl.sh $n sx 1 $(s 3000); bash high.sh $n 1 $(s 1500) $(s 150); MORE=$more METHODS=$methods bash real.sh $n $cpus
  NOCTL=1 bash runl.sh $n lx 1 $(s 120)
fi
[ -n "$ctl" ] || for k in "" spoil; do bash kernel.sh rows.$n $u $J $k || bad=1; done > out/$n/kernel.txt
[ -n "$ctl" -o $u = neon ] || for k in "" spoil; do bash kernel.sh rows.$n-avx2 avx2 $J $k || bad=1; done > out/$n-avx2/kernel.txt
[ -n "$ctl" ] || { ./hw lines$v $m.map rows 1 1 -- ./${m%1}.bin > rows.$n-$m; for k in "" spoil; do bash kernel.sh rows.$n-$m $m $J $k || bad=1; done > out/$n-${m%1}/kernel.txt; }
[ -n "$ctl" ] || { mkdir out/$n-wrong; cp out/$n/cpu.txt out/$n-wrong; python3 seeded.py out/$n-wrong $l $([ -n "$NO512" ] && echo avx2 || echo $u) 200 $BASES || bad=1; }
python3 table.py -o results.txt $n; exit $bad
