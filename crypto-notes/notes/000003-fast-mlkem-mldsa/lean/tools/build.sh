#!/bin/bash
# build.sh [MODULE..]: builds the modules, or all of them and the test programs. JOBS modules at most are built at one time,
# as far as GB of memory allow (by default what is available); tools/room.py keeps the queue.
set -e; cd "$(dirname "$0")/.."
[ -e .lake/packages/mathlib/.lake/build ] || lake exe cache get
sh tools/fresh.sh
ROOM=$(mktemp -d); export ROOM CORES=${JOBS:-$(nproc)} GB=${GB:-$(awk '/MemAvailable/ {print int($2 / 1100000)}' /proc/meminfo)}; trap 'rm -r "$ROOM"' EXIT
# Lake takes lean from a copy of the toolchain, made of links, in which room.py has its place
real=$(lean --print-prefix); copy=$ROOM/toolchain; mkdir -p $copy/bin; ln -s $real/{include,lib,share,src} $copy; ln -s $real/bin/* $copy/bin
ln -sf $PWD/tools/room.py $copy/bin/lean
build() { LEAN_ITSELF=$real/bin/lean LEAN_SYSROOT=$copy LAKE_OVERRIDE_LEAN=true LEAN_NUM_THREADS=256 lake build "$@"; }
[ $# = 0 ] || { build "$@"; exit; }
all=$(find Spec TCB Gen Witness Proof Challenge.lean Solution.lean -name '*.lean' | sed 's,/,.,g; s,.lean$,,')
build $all audit kemtop dsatop kemvectors dsavectors
lake env lean tests/Seam.lean; lake env lean tests/SeamSigs.lean
echo "COUNT $(echo "$all" | wc -l) modules besides those of base"
