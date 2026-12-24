#!/bin/bash
# rank.sh build circuit witnesses shape samples control : rank over GF(2^32) of the view on the fibre of the padded messages, from 3 x samples proofs.
# control 0 is the honest prover. Controls 1 to 4 set a needed mask to zero, and should lower the rank: 1 rows P, 2 pads and row R, 3 all tails, 4 two tails.
# Controls 5 and 6 zero only part of a mask, to see whether it has room to spare: 5 symbols of the upper rows P, 6 pads and row R in component 3.
[ $# = 6 ] || { echo "rank.sh build circuit witnesses shape samples control" >&2; exit 2; }
set -o pipefail; ulimit -s 65536; export OMP_NUM_THREADS=1 TOY=1; P=$(dirname "$0")/bin/$1/prover_test; [ -x "$P" ] || { echo "run build.sh first" >&2; exit 1; }; T=$(mktemp -d) || exit 1; trap 'rm -r "$T"' EXIT
RANK=0,$6 "$P" "$2" $4 "$3" 3 "$T/0" > /dev/null || exit 1; for i in 1 2 3; do RANK=$i,$6 "$P" "$2" $4 "$3" $5 "$T/$i" > "$T/o$i" & p[i]=$!; done; e=0; for i in 1 2 3; do wait ${p[i]} || e=1; done; [ $e = 0 ] || exit 1
echo -n "$1 $4 control $6: "; RKF=$(tail -1 "$T/o1" | cut -d' ' -f2) "$P" "$2" $4 "$3" 1 "$T/x" "$T"/[0-3] | tail -1
