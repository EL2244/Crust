#!/bin/bash
# files.sh OUT : builds the tools, compiles the circuits (OUT/circuits), and derives the graded tower's circuit file (OUT/tower),
# the short tower's (OUT/short) and the programs of the seal's wallet proofs (OUT/seal, where the circuit W has the name V).
set -eo pipefail; here=$(cd "$(dirname "$0")"; pwd); C=$here/../../..; T=$C/systems/tower-specification; M=$C/systems/proof-tower-machine-checks
mkdir -p $1; cd "$1"; mkdir -p graded seal
bash $M/image/tools.sh; bash $T/proofs/build.sh
(cd "$T"; RUSTFLAGS="-C target-cpu=native" cargo build --release -q --features graded --bin payments --target-dir target/graded)
sh $T/circuits/make.sh circuits > /dev/null
for e in circ adv wit vars; do
  cp circuits/graded-V.$e graded/V.$e; cp circuits/graded-S.$e graded/S.$e
  cp circuits/graded-W.$e seal/V.$e; cp circuits/graded-S.$e seal/S.$e
done
BOUND=1 python3 $M/image/compile.py $here/graded.txt graded tower
python3 $M/image/compile.py $M/image/main.txt circuits short | tail -1
cd seal; mv V.adv adv.V; mv S.adv adv.S; cp ../tower/tag.bin .
echo 1,26,10,1,209,2225,17,8,15,1,2,0,4,8 > V.shape
echo 1,27,10,1,219,2441,15,10,15,1,2,0,0,8 > S.shape
for x in V S; do echo -n "seal's $x "; HINTS=761 $C/shared/wallet-proof/bin/emit $x.circ $(cat $x.shape) $x.prog $x.exp adv.$x.leaf; done
sha256sum V.prog S.prog V.circ S.circ V.exp S.exp
