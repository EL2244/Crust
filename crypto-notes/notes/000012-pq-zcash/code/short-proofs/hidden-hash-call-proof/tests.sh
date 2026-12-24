#!/bin/sh
# Run after build.sh. Every line is deterministic; cycle counts are discarded.
cd "$(dirname "$0")"; O=${O:-.}
exec 2>/dev/null
while read name a b c d e f g h i j k l m blocks live; do
  case $name in *4032) n=6 z=4;; *504) n=40 z=30;; *) n=60 z=40;; esac
  echo "== $name"
  $O/prove $a $b $c $d $e $f $g $h $i $j $k $l $m 1 $n $blocks $live
  $O/prove $a $b $c $d $e $f $g $h $i $j $k $l $m 1 -$z $blocks $live | tail -1
  [ $n = 6 ] || $O/prove $a $b $c $d $e $f $g $h $i $j $k $l $m 1 cheat $blocks $live | tail -1
done < shapes.txt
echo "== commitment: honest, false value, flips, off-code word, rational word"
$O/test-commitment 2560 668 79 16 2 79 8 8 337 1 20
# mu = 0: no gadget, and the combined row is sent instead.
$O/test-commitment 2048 330 58 13 2 54 9 0 250 1 10
echo "== commitment: adaptive cheater on the query round"
for s in 1 2 3; do SEED=$s $O/test-commitment 256 60 2 5 2 8 0 8 0 1 -3000 | tail -1; done
$O/test-commitment 256 60 4 5 2 8 0 8 0 1 -3000 | tail -1
$O/test-commitment 512 100 3 6 2 8 0 16 0 1 -1500 | tail -1
echo "== commitment: rank of the view; drop 1 to 3 are controls"
for z in 0 1 2 3; do ZK=$z $O/test-commitment 256 41 6 5 2 9 0 8 0 1 0 | tail -1; done
ZK=0 SP=4 $O/test-commitment 256 55 8 6 3 20 0 8 0 1 0 | tail -1
echo "== layer kernel"
for a in "3 1 6 1" "3 1 12 1 63" "2 1 12 1" "3 8 2 1"; do $O/test-layer $a; done
