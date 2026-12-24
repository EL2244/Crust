# chains.sh DIR : test chains of the first stage with real proofs, as DIR/*.ch, their altered copies as DIR/alt/*.ch, and their circuit files in DIR/files. J = processes; WALKS, HONEST = how many; SEED0 shifts the seeds; PICK selects commands by a pattern
cd "$(dirname "$0")"; export H=$PWD C=$PWD/../logged-design/chain D=$1 REAL=lans THR=1; mkdir -p $D/alt $D/log; ulimit -s 262144; s0=${SEED0:-0}
for b in 0:Q:64 0:Q:64+256 0:Q:256; do (cd "$C" || exit; BR=$b python3 -c "from ledger import *; lib(1).sites([])"); done
{ for s in relation validator honest device.windows.misc.once clear host founding caps; do echo "BR=0:Q:64 SEC='${s//./ }' DUMP=$D python3 $C/suite.py"; done
  echo "BR=0:Q:64,40:Q:64:PRC=2:NSEAL=2 SEC=branch DUMP=$D python3 $C/suite.py"; echo "BR=0:Q:64,40:Q:256 SEC=branch DUMP=$D python3 $C/suite.py"; echo "DUMP=$D python3 $C/edges.py Q"
  echo "BR=0:Q:64+256,1050:Q:256:PRC=2 STOPS=8,1030 LEN=30 python3 $H/honest.py $D/cross"
  for i in $(seq ${WALKS:-12}); do echo "SEED=$((s0 + i)) RUNS=1 STEPS=170 BR=0:Q:64 DUMP=$D python3 $C/walks.py"; done
  for i in $(seq ${HONEST:-12}); do b=0:Q:64; [ $((i % 4)) = 0 ] && b=0:Q:256; [ $((i % 4)) = 1 ] && b=0:Q:64,60:Q:64:PRC=2:SUB=9999999999999,500:Q:256; echo "SEED=$((s0 + i)) BR=$b STOPS=8,50,490,900 LEN=15 python3 $H/honest.py $D/honest$i"; done
} | grep "${PICK:-.}" | cat -n | while read n c; do echo "cd $C; $c > $D/log/$n.out 2>&1"; done | xargs -d '\n' -P ${J:-4} -n 1 bash -c || bad=1
ls $D/*.ch | xargs -P ${J:-4} -I{} bash -c 'python3 $H/alter.py {} $D/alt/$(basename {}) ${ALT:-12} > $D/log/alt-$(basename {}).out 2>&1' || bad=1
for f in $D/*.ch; do python3 export_files.py $f $D/files || bad=1; done
[ -z "$bad" ] || { echo "FAILS: a program that makes chains; see $D/log"; exit 1; }
