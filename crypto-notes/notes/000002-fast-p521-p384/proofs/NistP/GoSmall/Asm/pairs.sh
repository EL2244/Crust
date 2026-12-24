#!/bin/sh
# pairs.sh (after regen.sh dump; needs pairsx, stagex and lanex on the path): cuts the lanes out of avx2.S, and finds their certificates
cd "$(dirname "$0")"; set -e
for c in 384 521; do pairsx avx2.S $c pairs$c.fn pairs$c.txt | grep false || true; done
python3 pairs.py > /dev/null
ls Pairs*/*.stages | xargs -P ${J:-16} -I{} sh -c 'python3 ../../../tools-machine/stage.py lean {} -o $(dirname {})' | grep -v ': PROVED' || true
rm -f Pairs*/*/*.spec
