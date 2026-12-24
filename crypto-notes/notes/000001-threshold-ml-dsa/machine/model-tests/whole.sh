#!/bin/bash
# whole.sh WORK OUT: runs make of quorum-65 whole for both processors on the model. WORK is a build of quorum-65 (build.py), OUT a folder of its own.
set -e; H=$(dirname "$(realpath "$0")"); W=$(realpath "$1"); L=${LEANROOT:-$(cd "$H" && lean --print-prefix)}/bin/lean; mkdir -p "$2"; cd "$2"
export LEAN_PATH=$W/obj:$PWD; ulimit -s 4000000
for T in X64 A64; do
  sed -e 's/noncomputable section/section/' -e "s/^namespace \(.*Moulin$T\)$/namespace \1C\nopen Moulin$T/" -e "s/^end \(.*Moulin$T\)$/end \1C/" \
    "$W/src/MoulinBinary/Bin/Moulin${T}Data.lean" > Data$T.lean
  $L --tstack=2000000 -DmaxRecDepth=100000 -o Data$T.olean Data$T.lean
done
for t in x64 a64; do $L -j1 --tstack=3000000 --run "$H/Whole.lean" $t > $t.txt & all="$all $!"; done; for p in $all; do wait $p; done
for t in x64 a64; do echo "== $t"; python3 - $t.txt <<'E'
import json, re, sys
from cryptography.hazmat.primitives.asymmetric import mlkem
for l in open(sys.argv[1]):
    if not l.startswith('seed'): print(l, end=''); continue
    d, k = (bytes(json.loads(x)) for x in re.findall(r'\[[\d, ]+\]', l))
    print('key equal to that of a stock library', mlkem.MLKEM768PrivateKey.from_seed_bytes(d).public_key().public_bytes_raw() == k)
E
done
