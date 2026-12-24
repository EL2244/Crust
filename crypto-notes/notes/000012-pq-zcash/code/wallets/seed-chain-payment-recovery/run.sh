#!/bin/bash
# run.sh writer | reader | hostile | day | month | times | estimates : writes the .out files of that part; times go to stderr, except in the part times
cd "$(dirname "$0")"; export PYTHONHASHSEED=0 JOBS=${JOBS:-1}; P=python3
[ -x reader/opening ] || { echo "run build.sh first" >&2; exit 1; }
par(){ local t=$(mktemp -d) i=10 c; for c in "$@"; do [ $(jobs -r | wc -l) -lt $JOBS ] || wait -n; eval "$c" > $t/$i & i=$((i+1)); done; wait; cat $t/*; rm -r "$t"; }   # JOBS at a time, output in order
case $1 in
writer) cd writer || exit; for s in payments negatives accept coin_selection; do $P $s.py > $s.out; done; bash size.sh > size.out || exit 1
  par "$P schedules.py "{"1 24 0 60","1 24 1 60","1 2 0 60","2 24 0 60","2 24 1 60","2 2 1 60","1 24 1 60 control","2 24 1 60 control"} > schedules.out;;
reader) cd reader || exit; ./opening > opening.out; par "./row_sizes > row_sizes.out" "$P mutate.py > mutate.out" "$P share.py > share.out" "$P pad_breaks.py > pad_breaks.out"
  par LEDGER={1,2}" "{"CUT=8 $P joined.py 0:15 330","$P joined.py 15:30 330"} "LEDGER=1 SMALL=4 $P joined.py "{0:1,1:2}" 200 real" "LEDGER=2 SMALL=4 $P joined.py 2:3 200 real" \
    OFF={index,class,held,newkeys}" LEDGER=1 CUT=8 SMALL=0 $P joined.py 0:6 260" > joined.out;;
hostile) cd hostile || exit; for s in malformed pads ties steps deletions; do $P $s.py > $s.out; done; for s in files grind; do par "$P $s.py "{1,2} > $s.out; done
  $P dump_requests.py; ./fuzz 12000 rq*.bin > fuzz.out; rm rq*.bin
  ($P hosts.py 80 2,intact 1,intact 2,clone,replay 1,clone 2,clone,host 1,clone,host; $P hosts.py 30 1,clone,host,sync 2,clone,host,sync) > hosts.out
  $P liars.py 6 aim ledger1,aim aim,held ledger1,aim,class aim,index ledger1,aim,index ledger1,top,cut,perm,probe,off,size top,cut,probe,off,size > liars.out;;
day) cd reader || exit; export MORE=0
  par LEDGER={1,2}" FB=32 $P day.py "{1,6.3,10,30}" 36" "FB=24 $P day.py 100 6" > day.out
  par "TAB=0 $P day.py "{"10 24 "{1,2,3,4,8,16,64},"1 6 16"} "LEDGER=1 FB=16 $P day.py 10 5 16" "LEDGER=1 FB=8 "{FLOOD=300,"FLOOD=2400 LATE=2"}" $P day.py 10 36" > junk.out;;
month) cd reader || exit; par "$P month.py 10 30 1" "LEDGER=1 $P month.py 10 30 3" > month.out;;
times) cd reader || exit; (grep -m1 'model name' /proc/cpuinfo; echo 16 lanes; bash bench.sh 16 native && echo 8 lanes && bash bench.sh 8 haswell) > bench.out || exit 1
  (grep -m1 'model name' /proc/cpuinfo; LEDGER=1 FB=32 $P day.py 10 36 2>&1 >/dev/null) > times.out;;
estimates) cd reader || exit; $P estimates.py > estimates.out;;
esac
