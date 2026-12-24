#!/bin/bash
# inputs.sh: the inner proofs and the programs, in work/. The test circuit has 1,532 calls. Run payments.sh first, or
# the rows for a payment are left out.
set -eo pipefail
cd "$(dirname "$0")"
mkdir -p work
W=../../../shared/wallet-proof
[ -x $W/bin/prove ] || bash $W/build.sh 2> /dev/null
S=1,22,10,1,121,1203,17,8
python3 $W/sample.py 380 8 8 work/test.circ work/test.wit
$W/bin/emit work/test.circ $S work/test.prog | cut -d, -f1-3
$W/bin/prove work/test.circ $S work/test.wit 8 work/test.rec > /dev/null
cp work/test.prog work/test-exports.prog
bin/programs exports work/test-exports.prog
[ ! -e work/tower/records ] || { cp work/tower/files/union.prog work/pair.prog; cp work/tower/records work/pair.rec; }
shape() { grep "^$1 " shapes/wrap.txt | cut -d' ' -f2; }
for x in test:inner pair:pair-inner; do
  n=${x%:*}
  [ -e work/$n.prog ] || continue
  for d in 5 6; do bin/wrap e work/$n.prog $(shape ${x#*:}) $d work/$n-inner$d.prog; bin/programs show work/$n-inner$d.prog; done
done
