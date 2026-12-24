#!/bin/bash
# image.sh FILES LEAN DIR : compiles the ranked merges over the tower's circuit file in FILES, packs them, and runs Lean's tests imageU and hide
# with the program LEAN (lean/Ranked.lean), first on the true file and then one part (PART) on programs with a check left out, or with a constraint added (96 on a fresh word, 97 and 98 on a pad).
# No check has the number 99, so these parts must pass on the programs made with it, as the parts on hiding must with 96.
set -e; F=$(realpath $1); L=$(realpath $2); H=$(cd "$(dirname "$0")"; pwd); bash $H/../build.sh compile-ranked-hooks; mkdir -p $3; cd "$3"; ulimit -s 4000000
files() { rm -rf "$1"; mkdir $1; cp $F/{batch.kf,union.prog,union.prog.cov,reg.txt} $1; cp $F/tag.bin $1/tag; }
rm -f *.log; files true; bash $H/make.sh true 0; python3 $H/image.py $F true true/out; $L true/out
cut() { # CHECK STATUS PART..
  local c=$1 want=$2 d=cut-$1-$3 s=0; shift 2; files $d; DEL=$c python3 $H/make.py $d 0 > /dev/null; python3 $H/image.py $F $d $d/out > /dev/null
  $L $d/out "$@" > $d.out || s=$?; [ $s = $want ]; echo "$([ $c -ge 96 -a $c -le 98 ] && echo with constraint || echo without check) $c, $*: $(cat $d.out)" > $d.log; rm -r "$d"; }
for some in "99,0,Bs.text,Bs.body,M2.text,M3.text,M4.text,W1.text,Bs.hide,M4.hide 30,1,Bs.text 31,1,Bs.text 32,1,Bs.text" "33,1,Bs.text 34,1,Bs.text 11,1,Bs.body 35,1,M2.text" \
            "36,1,M3.text 37,1,M3.text 38,1,M4.text 39,1,M4.text" "96,0,Bs.hide,M4.hide 97,1,Bs.hide 98,1,M4.hide"; do
  pids=; for d in $some; do cut ${d//,/ } & pids="$pids $!"; done; for p in $pids; do wait $p; done
  for d in $some; do set -- ${d//,/ }; cat cut-$1-$3.log; done
done
