#!/bin/bash
# lean_check.sh RUNCHECKERS FILES : runs the checkers written in Lean on the loaders' layouts for the shapes of Appendix A, and on altered layouts.
# RUNCHECKERS is LayoutCheckers/RunCheckers.lean, compiled. FILES holds the tower's V.circ and S.circ. Run build.sh for the three prototypes first.
R=$(realpath $1); F=$(realpath $2); cd "$(dirname "$0")"; H=$PWD; mkdir -p work/lean; cd work/lean || exit; ulimit -s 1000000; export TOY=1
cp $F/V.circ value; cp $F/S.circ signature; [ -f test ] || WIDE=1 python3 $H/../../shared/flat-proof/sample_circuit.py 380 9 0 1 test /dev/null
E=$H/../../shared/wallet-proof; gcc -O2 -march=native -w -c $E/keccak8.c && g++ -std=c++20 -O2 -march=native -fno-strict-aliasing -w $E/emit.cpp keccak8.o -o emit || exit 1
base(){ ./emit $1 1,25,10,1,$2,15,1,1,0,0,0 /dev/null $1.exp > /dev/null; }   # the base proof's expansion of a file
base value 177,1878,13,8; base signature 187,1985,15,10
python3 $H/three-trees/product.py value signature 11 product; python3 $H/three-trees/joined.py product 9 joined
echo "value: $($R loads value value.exp); signature: $($R loads signature signature.exp); value against the other expansion: $($R loads value signature.exp)"
one(){ k=$1; n=$2; c=${n%-*}; s=$(grep "^$n " $H/$k/shapes.txt | cut -d' ' -f2); d=$k.$n$3
  XDUMP=$d DEFS=$d.defs $H/bin/$k/verifier_test $c $s /dev/null 0 8 $d.prog > /dev/null; [ $c = product ] && k=product
  [ -z "$3" ] || { python3 $H/alter_layout.py $d $3 $d; $R digest $k $s $c $d $d.digest; }
  echo "$1 $n${3:+, $3}:" $($R $k $s $c $d $d.defs $d.digest value signature | paste -sd';'); }
export -f one; export R H
xargs -P ${JOBS:-1} -L 1 bash -c 'one "$@"' - << E | sort
one-tree test-28132
one-tree value-34588
one-tree signature-33600
one-tree value-37732
one-tree signature-36468
dials test-26629
dials value-32437
dials signature-30181
dials value-34965
dials signature-32417
three-trees value-30518
three-trees signature-29634
three-trees value-31990
three-trees signature-30990
three-trees value-31698
three-trees signature-30690
three-trees value-30486
three-trees signature-29618
three-trees joined-33906
three-trees joined-36190
three-trees product-33562
three-trees product-35692
$(for a in glue-term word-slot constant gate-input extra-term; do for x in "one-tree value-34588" "dials value-32437" "three-trees product-33562"; do echo $x $a; done; done)
E
