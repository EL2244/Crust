#!/bin/bash
# lean_completeness.sh [DIR] : runs cgOk and backOk, the Lean tests behind completeness (after build.sh tests; needs lean and leanc).
# It takes the layouts of a small circuit, and, with a directory of circuit files, those of the block circuit at each certified shape.
# At the small shapes and the first certified one it also alters the layout in six ways, and on the block circuit it tries another rank.
[ -z "$1" ] || D=$(realpath -e "$1") || exit; cd "$(dirname "$0")/.." || exit; ulimit -s 1000000
[ -x bin/verifier-hooks ] || { echo "run build.sh first" >&2; exit 1; }
python3 tests/lean/build.py bin/lean-back || exit 1; W=bin/run-back; mkdir -p $W; status=0
back() { # SHAPE CIRCUIT [alter]
  rm -f "$W"/{layout,hints}; XDUMP=$W/layout DEFS=$W/hints bin/verifier-hooks "$2" $1 /dev/null 0 8 > /dev/null
  [ -s $W/layout -a -s $W/hints ] || exit 1
  echo "SHA-256 of the circuit $(sha256sum < "$2" | cut -c1-16), of the layout $(sha256sum < $W/layout | cut -c1-16)"
  bin/lean-back/agreement back $1 "$2" $W/layout $W/hints $3 || status=1
  [ -z "$3" -o -n "$TOY" ] || { echo -n "  rank 2: "; ! bin/lean-back/agreement back ${1%3}2 "$2" $W/layout $W/hints || status=1; }
}
export TOY=1
python3 ../../shared/flat-proof/sample_circuit.py 30 65 3 2 $W/copies $W/w && python3 tests/lean/flatten.py $W/copies $W/c || exit 1
for S in 6,6,3012,15,256,1500,4,65,5,7,1,0,0,0,4,4,3,4,1924,14,8,8,175,4,1,4:1,1,0,0,3 \
         6,6,3012,15,256,1500,4,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4:1,1,0,0,3; do
  echo "shape $S"; back $S $W/c alter
done
[ -n "$D" ] || exit $status; unset TOY; alter=alter
while read name S rows; do echo "$name, on the block circuit"; back $S "$D/c.65" $alter < /dev/null; alter=; done < shapes.txt
exit $status
