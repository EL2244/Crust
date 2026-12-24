#!/bin/bash
# all.sh 5|8 : builds the signer of that degree and the device images, runs them on the emulator
[ "$1" = 5 ] || [ "$1" = 8 ] || { echo "usage: all.sh 5|8" >&2; exit 2; }
set -o pipefail; cd "$(dirname "$0")" || exit; export D=$1; k=$((D/2+1-D/8)); mkdir -p build
(cd ..; cargo build -q --release $([ $D = 8 ] && echo --features d8) || exit 1) || exit 1
cp "${CARGO_TARGET_DIR:-../target}/release/poseidon-signer" build/signer$D || exit 1
python3 poseidon_asm.py || exit 1
{ for a in "0 $k 0 0 1" "0 $k 0 1 4" "0 $k 1 1 3" "0 $k 1 2 1" "0 $((k+1)) 1 1 16" "1 4 0 1 3" "1 4 1 1 2" "1 5 1 1 3" "1 6 1 1 2"; do python3 run.py $a || exit 1; done
echo two images, tenth word; SALT=1 python3 run.py 0 $k 0 1 1 && SALT=1 X=" -DC0=1" python3 run.py 0 $k 0 1 1 && TEN=1 python3 run.py 0 $k 0 1 1 || exit 1
echo flash wait states; WS=1 python3 run.py 0 $((k+1)) 1 1 1; } | python3 summary.py
