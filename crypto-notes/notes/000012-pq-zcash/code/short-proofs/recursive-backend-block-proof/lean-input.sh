#!/bin/bash
# Inputs for the test drivers of the verifier in Lean (lean/short-proofs/recursive-backend-block-proof/Verifier/Tests).
# lean-input.sh toy DIR                     : the two vectors of ToyProgramRun.lean (build terminal-nochild and compile-batch-hooks first)
# lean-input.sh pack IMAGE LIST TABLE PROOF : standard input for CheckRun.lean (build terminal first; TABLE is /dev/null for the cycle)
H=$(realpath "$(dirname "$0")"); hex() { od -An -v -tx1 "$1" | tr -d ' \n'; echo; }
if [ "$1" = pack ]; then hex $2; $H/bin/terminal i $2 | head -1 | cut -c1-64; hex $3; hex $4; hex $5; exit; fi
out=$(realpath "$2"); cd "$H" || exit; ulimit -s 65536; mkdir -p d; export SECRET=d/secret SEED=0 OMP_STACKSIZE=64M
bin/compile-batch-hooks - d/toy > /dev/null; echo src > d/src
python3 -c "
import hashlib
for f,n in ('secret',32),('in',288): open('d/'+f,'wb').write(hashlib.shake_128(f.encode()).digest(n)); open('d/'+f+'.lst','wb').write(hashlib.shake_128(f.encode()).digest(32))"
# the four-call program under a 132-bit program layer of one level, then the upper layers of two shipped shapes
G="lam=132 V=12 R=24 nb=4 nw=128 ai=8,8,8 ab=4 deg=64 kc=1 lag=1 spg=0"
N="layer mp=1 s=120 L=20 D=6 k=1560 k2=26 eta=2 q=13 a=2100 t=1482 m0=9,4,2 t0=527 sig0=2 lw0=118.0941 thrgam=140737488355328 thrpin=140737488355328 thrq=8666956741871 dep=8x2 iid=1 nodes=88 gx=1 ns=1 ra=60,2"
{ echo "$G"; echo "$N"; tail -1 shapes/tower-fast-512.txt; } > d/two-layers
{ echo "$G"; echo "$N dz=16"; tail -2 shapes/cycle-three-layers.txt; } > d/three-layers
for v in two-layers three-layers; do
  bin/terminal-nochild m d/img 1 1 1 d/toy d/$v d/src > /dev/null; bin/terminal-nochild p d/img d/toy.ops d/proof d/in d/in.lst | tail -1
  { hex d/img; hex d/in.lst; hex d/proof.0; } > $out/$v.hex
done
