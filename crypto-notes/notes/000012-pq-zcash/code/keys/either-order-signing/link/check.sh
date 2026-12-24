#!/bin/bash
# check.sh MATHLIB OUT : Lean's tests on the two circuit files in work/, and on altered copies. Output: check.out
# MATHLIB and OUT are as for ../../../systems/proof-tower-machine-checks/build.py.
set -eo pipefail; cd "$(dirname "$0")"; W=${WORK:-work}; [ -f $W/one.link ] || bash build.sh
python3 ../../../systems/proof-tower-machine-checks/build.py "$1" "$2" $LEAN_FLAGS --unit keys/either-order-signing circuit/LinkCircuit.lean > /dev/null
L="$2/bin/linkcircuit"; ulimit -s 1000000
alter() { python3 -c "
import sys; b = bytearray(open(sys.argv[1], 'rb').read()); b[8 * int(sys.argv[2])] ^= 1; open(sys.argv[3], 'wb').write(b)" "$@"; }
run() { printf '%-44s %s\n' "$1" "$($L check $s $2 $3 $W/$s.adv $4 | tr '\n' ' ')"; }
{
echo "chain id $($L chain), in schemes.h: $(grep -o 'CHAIN.*' schemes.h | head -1)"
for s in one many; do
  F=$W/$s; echo "== $s"
  $L text $s | cmp - circuit/$s.txt && echo "circuit/$s.txt is the text of the relation"
  run "the file" $F.circ $F.exp $F.sec
  run "without the circuit's rows" $F-hollow.circ $F-hollow.exp $F.sec
  for w in 7 407 2007 4007; do alter $F.exp $w $W/altered; run "word $w of the expanded circuit altered" $F.circ $W/altered $F.sec; done
  for w in 3 20 40 110 150; do alter $F.sec $w $W/altered; run "word $w of the lane's section altered" $F.circ $F.exp $W/altered; done
done
} | tee check.out
