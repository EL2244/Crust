#!/bin/bash
# rank_all.sh : rank.sh on small shapes, after test.sh. With the merged residue the view meets one more equation over GF(2^128), which reads the statement: four symbols are determined, and witnesses of one statement are compared.
cd "$(dirname "$0")" || exit 1; [ -x bin/one-tree/prover_test ] || { echo "run build.sh first" >&2; exit 1; }; SC="python3 ../../shared/flat-proof/sample_circuit.py"; r(){ for c in $5; do bash rank.sh $1 work/$1/c work/$1/$2 $3 $4 $c || exit 1; done; }; T=work/three-trees
r one-tree w 4,11,0,12,59,621,6,8,4,7,1,0,5 600 "0 1 2 3 4 5 6"; r dials w 5,11,4173,12,78,702,6,8,4,7,1,0,5,0,7 600 "0 1 2 3 4 5 6"
r three-trees w 8,12,4491,12,200,2000,6,11,5,7,1,0,5,0,7,3,3,9,3334,12,20,21,128,6,0,8:1,1,0,2 1000 "0 1 2"
$SC 48 8 0 4 $T/ca $T/sa 1 same && $SC 40 10 0 4 $T/cb $T/sb 2 same && python3 three-trees/product.py $T/ca $T/cb 11 $T/c $T/sa $T/sb $T/s || exit 1
r three-trees s 4,12,4491,12,200,2000,6,11,6,7,1,0,5,0,7,3,3,9,3334,12,20,21,128,6,1,8:1,1,0,2 1000 "0 1 2"
r multiplier w 4,11,0,12,60,621,6,8,4,0,5 800 "0 1 2 3 4 5 6"
