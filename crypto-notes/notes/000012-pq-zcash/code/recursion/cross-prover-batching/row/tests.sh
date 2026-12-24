#!/bin/sh
# tests.sh [dir]: positive and negative tests on the programs built in dir; counts only.
o=${1:-bin}; w=$o/wires
cut_() { sed 's/ | .*//'; }
echo "== wallet proofs: honest, against the reference verifier"; REF=8 $o/wallets 32 1 $w | cut_
echo "== cheating provers, then the same with the catching checks off"
for p in 1:16 2:16 3:16 4:16 5:16 11:16 12:16 6:8 7:2 8:4 9:1 10:9; do
  REF=2 $o/wallets 6 2 $w.bad ${p%:*} | cut_; SKIP=${p#*:} $o/wallets 6 2 $w.bad ${p%:*} | cut_ | sed 's/; failing.*//'; done
for p in 13:1 14:2 15:4; do
  $o/wallets 6 2 $w.bad ${p%:*} | cut_; LAX=${p#*:} $o/wallets 6 2 $w.bad ${p%:*} | cut_ | sed "s/; failing.*/ with tests ${p#*:} of Coins off/"; done
echo "== proving twice"; $o/reuse 20
echo "== aggregator"; $o/node t 5 $w 12
echo "== validator: the files of a batch, then with a byte added to the records"
$o/node p 5 $w 32 1 $w.batch >/dev/null; $o/node v 5 $w.batch | sed 's/, batch proof.*//'
printf x >> $w.batch.rec; if $o/node v 5 $w.batch >/dev/null; then echo accepted; else echo refused; fi
echo "== a bad proof: dropped, then forced in as [checks off, lie: validator]"
for p in 1:2 2:2 3:2 4:2 5:2 11:2 12:2 6:1 7:1 8:1 9:1 10:1 13:64 14:64 15:64; do
  $o/wallets 1 3 $w.bad ${p%:*} >/dev/null; printf 'cheat %s: ' ${p%:*}; $o/node c 5 $w $w.bad 0 ${p#*:} 16 32; done
echo "== all wallets and the aggregator alter the hash: kind, role, [checks off: validator]"
for p in 1:81:256 1:82:256 1:83:256 1:84:256 1:87:256 2:81:256 2:86:256 3:81:512 3:82:512 3:83:512 3:84:512 3:85:512 3:86:512 3:87:1792 4:82:4 4:83:768 5:87:1024 6:87:1280 7:87:1536 8:87:1536; do
  k=${p%%:*}; r=${p#*:}; a=${r#*:}; r=${r%:*}; $o/wallets 32 4 $w.bad $((256 * k + r)) 4 >/dev/null; printf 'kind %s, role %s: ' $k $r; $o/node o 5 $w.bad $((256 * k + r)) 0 $a; done
rm -f "$w" "$w.bad" "$w.batch.rec" "$w.batch.pi"
