#!/bin/bash
# tests.sh DIR [shape..] : flips and cheating provers, after prepare.sh. DIR/forged has a false list and an input that
# satisfies the block circuit for it, with a false accumulator. The controls need build.sh compile-seal-hooks
. "$(dirname "$0")/common.sh"; export SEED=1 MORE=1; rm -f free.*
cheat() { $T c $img $prog input.0 list $1 "${@:2}" | grep ' cheat ' | cut -d: -f2 | sed 's/ no nonce//' | paste -sd';'; }
K=$(od -An -tx1 -v key | tr -d ' \n'); echo "== files that must not load"
load() { grep -v '^#' $H/shapes/recursive-design-two-layers-faster.txt | sed "$1" > shape.bad; $H/bin/terminal m image.bad 1 1 1 sent shape.bad tag | cut -c1-60; }
echo "a last layer that Theorem 5 of the staggered test does not cover: $(load '3s/a=522 t=229 m0=10,4,1/a=520 t=233 m0=74/; 3s/l2=[0-9.]*/l2=114.8/')"
echo "seeds in a sponge: $(load '2s/$/ fr=1 vg=16/')"
mkdir -p moved; python3 $H/recursive-design/move_counter.py c.65 moved/c.65 && $H/bin/compile-seal moved cut tag $K 65 3 0 18 54 1 555454444455 > /dev/null || exit 1
echo "a call of the block circuit in the suffix's rank: import check $($H/bin/check-seal-import moved cut 4 | cut -c1-4)"
for s in $(shapes "$@"); do image $s; echo "== $s"
 [ -f free.$prog ] || { { for i in {0..7}; do OMP_NUM_THREADS=1 $T w $img $prog input.0 list $i 8 & done; wait; } | awk '/^free/ {f++} /^flips/ {n+=$2; j++} END {print "one flip in each half word of the program input: " f+0 " of " n " break no constraint"; exit j != 8}' | tee free.$prog; [ ${PIPESTATUS[1]} = 0 ] || { rm "free.$prog"; exit 1; }; }
 $T n $img $prog input.0 list 3 | grep -v '^seed\|accepted 0 of 0 false\|: 0 false'
 echo "false accumulator:$(cheat 0 forged/input.0 forged/list)"
 [ $prog = suffix ] || continue
 for c in "1:error in a table" "6:accumulator not absorbed" "7:nonce not ground" "8:point moved"; do
  echo "${c#*:}, on a true and a false accumulator:$(cheat ${c%:*} input.0 list forged/input.0 forged/list)"; done
 for c in "50:0:forged/input.0:the last constraint" "51:6:input.0:the absorption" "1:7:input.0:the grinding"; do IFS=: read d m i n <<< $c
  DEL=$d $H/bin/compile-seal-hooks . cut tag $K 65 3 0 18 54 1 555454444455 > /dev/null || exit 1
  v=$($H/bin/check-seal-import . cut 16 | tail -1 | grep -o 'FAIL\|[A-Z ]*$'); cat tables >> cut
  $T m image.cut 1 1 1 cut shape.$s tag > /dev/null || exit 1
  echo "control without $n: import check $v;$(img=image.cut prog=cut cheat $m $i $(dirname $i)/list)"; done
done
