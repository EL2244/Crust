#!/bin/bash
# run.sh [time] : makes circuit files and 1,024 sample groups for each scheme in work/, and tests or times their seals. Output: seal.out
set -eo pipefail; cd "$(dirname "$0")"; H=$PWD; L=$H/../lane/bin; W=$H/../link/work; ulimit -s 65536
[ -f "$L"/slot_sample ] || bash ../lane/slot.sh build; [ -f bin/seal-one ] || bash build.sh; mkdir -p work; cd work
p=; for s in one many; do [ -f $s.list1024 ] || (
  "$L"/slot_program $s "$W"/$s.prog $s.slot > /dev/null; python3 "$H"/files.py $s.slot $s.image > $s.log & p=$!
  for i in 0 1 2 3; do "$L"/slot_sample $s "$W"/$s 256 $s.links$i $s.rows$i $i & p="$p $!"; done; for q in $p; do wait $q; done
  cat $s.links? > $s.links; cat $s.rows? > $s.rows; "$L"/slot_records $s $s.slot $s.links $s.rows $s.rec > /dev/null
  for n in 128 1024; do python3 -c "
b = open('$s.rec', 'rb').read()
open('$s.list$n', 'wb').write(($n).to_bytes(8, 'little') + b''.join(b[i * len(b) // 1024:][:32] for i in range($n)))"; done ) & p="$p $!"; done; for q in $p; do wait $q; done
export OMP_NUM_THREADS=1
seal() { "$H"/bin/seal-$1 admit $1.image $1.list$2 $1.rec $1.witness; "$H"/bin/seal-$1 prove $1.image $1.list$2 $1.witness $1.seal $3; "$H"/bin/seal-$1 verify $1.image $1.list$2 $1.seal $4; }
if [ "$1" = time ]; then for s in one many; do seal $s 1024 4 21; done; exit; fi
for s in one many; do
  echo "== $s"; cat $s.log
  for n in 128 1024; do echo "$n groups:" $(SEED=1 seal $s $n 1 1 | grep -o 'refused [0-9]*\|bytes [0-9]*\|^accepted'); done
  "$H"/bin/test-$s $s.image $s.list128 $s.rec
done | tee "$H"/seal.out
