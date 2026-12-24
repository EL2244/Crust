#!/bin/bash
# real.sh DIR [groups] : compiles the circuits of V and S and their verifiers, writes the image, proves payments on a synthetic chain,
# and compares the image with the page -> section2.out. DIR gets image, records and table, and the advice that Release.lean reads.
set -e; here=$(cd "$(dirname "$0")"; pwd); K=$here/../../..; T=$K/systems/tower-specification; n=${2:-256}
mkdir -p $1; cd "$1"
bash $K/shared/wallet-proof/build.sh > /dev/null 2>&1; bash $T/proofs/build.sh > /dev/null 2>&1
(cd "$T"; RUSTFLAGS="-C target-cpu=native" cargo build --release -q --features graded --bin payments --target-dir target/graded 2> /dev/null)
sh $T/circuits/make.sh circuits > /dev/null
for e in circ wit vars; do cp circuits/graded-W.$e V.$e; cp circuits/graded-S.$e S.$e; done
cp circuits/graded-W.adv adv.V; cp circuits/graded-S.adv adv.S
echo 1,26,10,1,209,2225,17,8,15,1,2,0,4,8 > V.shape
echo 1,27,10,1,219,2441,15,10,15,1,2,0,0,8 > S.shape
for x in V S; do HINTS=761 $K/shared/wallet-proof/bin/emit $x.circ $(cat $x.shape) $x.prog $x.exp adv.$x.leaf > /dev/null; done
python3 $here/build.py V.prog S.prog image V.circuit=V.circ V.expanded=V.exp S.circuit=S.circ S.expanded=S.exp V.shape=V.shape S.shape=S.shape > /dev/null
python3 $here/section2.py image
$T/target/graded/release/payments pay payments=$n branch=2 > /dev/null; cp pay/table table
python3 $K/systems/proof-tower-machine-checks/image/pack.py tag $K/short-proofs/graded-tower-seal/proofs/graded.txt | xxd -r -p > tag.bin
PAY=pay16384 bash $T/proofs/wallets.sh . . pay $n records > /dev/null 2>&1
