#!/bin/bash
# rerun.sh: in the Lake directory, after Dump/dump.sh: regenerates the generated files of this folder and prints what is not proved
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
set -e; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; ulimit -s 1000000
lake build seamc stagex > /dev/null; python3 NistP/Small/Seam/gen.py > .lake/seam.log; grep -v ': PROVED' .lake/seam.log || true
