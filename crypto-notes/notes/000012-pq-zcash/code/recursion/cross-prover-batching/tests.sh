#!/bin/sh
# tests.sh [dir]: positive and negative tests on the programs built in dir; counts only.
o=${1:-bin}; w=$o/wires
[ -x $o/wallets ] || { echo "run build.sh first" >&2; exit 1; }
cut_() { sed 's/ | .*//; /^min ms/d; s/ total best.*//'; }
echo "== statement"; $o/statement_test
echo "== leaf: honest messages, flips"; $o/wallets 30 1 $w | cut_; $o/leaf_flip $w | tail -1
echo "== leaf: cheats, then the same with the catching checks removed"
for p in 1:16 2:512 3:992 4:32 5:64 6:128 7:2 8:64 9:512 126:16 226:512; do
  $o/wallets 10 2 $w.bad ${p%:*} | cut_; SKIP=${p#*:} $o/wallets 10 2 $w.bad ${p%:*} | cut_; done
echo "== leaf: view simulation and two controls"; $o/leaf_zk 40; $o/leaf_zk 10 1; $o/leaf_zk 10 2
echo "== layers"; $o/layers_test 5 1 6 | cut_
echo "== commitment"; $o/pcs_test 7 1 10 | cut_
echo "== aggregator"; $o/wallets 32 1 $w >/dev/null; $o/node t 5 $w 24
echo "== validator: the files of a batch, then with a byte added to the records"
$o/node p 5 $w 1 $w.batch >/dev/null; $o/node v 5 $w.batch | sed 's/ x .*//'
printf x >> $w.batch.rec; if $o/node v 5 $w.batch >/dev/null; then echo accepted; else echo refused; fi
echo "== bad message forced in: [checks removed, cheat mode: rejected, verify], verify 1 accepted, -2 coins, -3 layers, -4 commitment"
for p in 1:16 2:1 3:7 4:4 5:2 6:2 7:32 8:2 9:1 125:64 225:1 3026:2; do
  $o/wallets 1 3 $w.bad ${p%:*} >/dev/null; printf 'cheat %s' ${p%:*}; $o/node c 5 $w $w.bad 0 ${p#*:} | sed 's/^[^:]*//'; done
rm -f "$w" "$w.bad" "$w.batch.rec" "$w.batch.pi"
