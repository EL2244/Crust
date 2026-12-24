# run.sh : the checks on the tables of the group and approval proofs, for both stages and three capacities
H=$(cd "$(dirname "$0")"; pwd); C=$H/../../logged-design/chain; D=$H/build; mkdir -p $D; ulimit -s 262144
for p in M Q; do
  mkdir -p $D/$p; cd "$D/$p" || exit; bash $C/payment/data.sh $p; . $C/payment/config.sh $p; G="g++ $F -DTEST -DBLD=SRC $I"
  for k in 128 256 512; do
    $G -DKS=$k -c $C/payment/circuit.cpp -o c.o & $G -DKS=$k -c $C/payment/vector.cpp -o v.o & $G -DKS=$k $H/free_cells.cpp -o free & $G -DKS=$k $C/payment/test_census.cpp -o census$k; wait
    g++ c.o v.o -o vector; ./vector d/k$k.stm d/k$k.wit ../$p$k > /dev/null; ./free > ../$p$k.free
    echo "census $p: $(./census$k | head -1)"
  done
  for f in "first in" "window" "read in" "box out" "gate xxy"; do echo "census $p without '$f': $(./census128 "$f" | grep '^K ')"; done
done
cd "$H" || exit; python3 group_tables.py $D M128 M256 M512 Q128 Q256 Q512
g++ -O2 -march=native -fno-strict-aliasing -w -I$C/approval approval_forms.cpp -o $D/forms; $D/forms > $D/forms.txt; python3 approval_tables.py $D/forms.txt
