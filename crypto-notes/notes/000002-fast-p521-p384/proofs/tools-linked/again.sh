#!/bin/bash
# again.sh OUT_DIR TEXT MAP: asks the solver about the changes that no state showed, and runs its states on the processor (ask-*, replay-*).
# A change that these states miss too is asked about again, among the states that a run can show, and run as the solver gives it (left-*).
set -eo pipefail; cd "$(dirname "$0")"; . ./bases.sh; o=$1; H="./hw $2 $3.map"; vl=$(( $(cat /proc/sys/abi/sve_default_vector_length 2> /dev/null || echo 16) * 8 ))
for m in text micro seeded; do [ -f $o/$m.txt ] || continue
  { grep -h ^MISSED $o/$m.txt || :; } | LC_ALL=C sort -u > $o/missed; $H questions $vl $o/missed | python3 ask.py > $o/ask-$m.txt; $H replay $o/ask-$m.txt -- ./$3.bin > $o/replay-$m.txt
  sed -n 's/^STILL [a-z]* //p' $o/replay-$m.txt > $o/still; { grep -v '=> info' $o/still || :; } > $o/missed
  $H placed $vl $o/missed | KEPT=$(sed -n '/^KEPT/{p;q}' $o/replay-$m.txt) python3 ask.py 20000000 $BASES > $o/placed
  for b in 20000000 $BASES; do      # a state without an access names no page
    { grep -E "page=$(printf %x $((0x$b + 0x1000)))( |$)" $o/placed; [ $b != 20000000 ] || grep -v page= $o/placed | grep -v ^ASKED; } > $o/missed || :
    [ ! -s $o/missed ] || BASE=$b $H exact $o/missed -- ./$3.bin
  done > $o/left-$m.txt
  left=$(wc -l < $o/still) info=$(grep -c '=> info' $o/still || :) caught=$(awk '/^REPLAYED/ {n += $4} END {print n + 0}' $o/left-$m.txt)
  none=$(sed -n "s/^ASKED.*'unsat': \([0-9]*\).*/\1/p" $o/placed | grep . || echo 0)
  echo "LEFT $left: unspecified $info, in no state of a run $none, caught $caught, missed $((left - info - none - caught))" >> $o/left-$m.txt
done; rm -f $o/missed $o/still $o/placed
tail -qn1 $o/ask-* $o/replay-* $o/left-*
