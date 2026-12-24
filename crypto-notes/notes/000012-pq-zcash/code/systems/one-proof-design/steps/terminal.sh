#!/bin/bash
# terminal.sh DIR [runs] : the terminal proofs of short-proofs/recursive-backend-block-proof over a block proof of the
# registry in DIR (with small.batch), at the shapes of that folder's cycle, refitted to our verifier.
set -eo pipefail; D=$(realpath $1); cd "$(dirname "$0")"; H=$PWD; S=$(realpath ../../../shared); N=$S/proof-node; T=$(realpath ../../../short-proofs/recursive-backend-block-proof)
if [ ! -f bin/terminal ]; then
  bash $T/build.sh compile-top
  A="-O3 -march=native -fopenmp -fno-strict-aliasing -w"; G="-DFORM=2 -DNW=6 -DFB0=1 -I$T/ranked -I$N/batch -I$N/common"
  gcc $A $G -c $T/ranked/ranked_join.c -o bin/join.o; ld -r bin/join.o bin/o/*.o -o bin/join.x; objcopy -w --keep-global-symbol='nx_*' bin/join.x
  g++ $A $G -O1 -std=c++17 -fpermissive $T/ranked/compile_ranked.cc bin/o/{blake3,commit,formats}.o -o bin/compile-terminal
  g++ $A -std=c++17 -I$T/terminal -I$S/terminal-layers -I$S/terminal-common $T/terminal/terminal.cpp $T/bin/o/top.x bin/join.x -o bin/terminal
fi
cd "$D"; ulimit -s 65536; export OMP_STACKSIZE=64M SECRET=secret SEED=1 FM=block.fm TABLE=digest; head -c 32 /dev/urandom > secret; head -c 64 /dev/zero > tag
PYTHONPATH=$H python3 -c "
from options import *
from history import dig
(items, b), = blocks(1)
st = statement(items, b)
open('child', 'wb').write(st + b[160:]), open('digest', 'wb').write(dig(st, registry.TREE['block'][1])), open('head', 'wb').write(st[:64])"
$H/bin/compile-terminal block.fm term tag 0 3 > term.counts; head -1 term.counts | cut -d' ' -f1-8; $H/bin/terminal a block.fm term > /dev/null
for l in two three; do
  python3 $S/terminal-common/refit.py $T/shapes/cycle-$l-layers.txt term.counts > term-$l.txt
  echo "$l layers: $(python3 $T/bounds/round_errors.py term-$l.txt | tail -1)"
  fd=$($H/bin/terminal m term-$l.img 1 1 1 term term-$l.txt $T/terminal/* | cut -c1-64)
  WARM=1 $H/bin/terminal p term-$l.img term proof $(yes child head | head -${2:-3}) | tail -1
  $H/bin/terminal v term-$l.img $fd head proof.0 20
  (head -c 31 digest; echo) > other; echo "another statement: $(TABLE=other $H/bin/terminal v term-$l.img $fd head proof.0 | cut -d'|' -f1)"
done
