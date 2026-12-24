#!/bin/bash
# macos.sh: builds this library and pqb for macOS on Apple silicon in $CMP, and times back-to-back calls into $CMP/out, for
# report.py warm. With CC set, for a cross build, it stops after the build.
[ "$(uname -sm)" = 'Darwin arm64' ] || [ -n "$CC" ] || { echo 'macos.sh needs macOS on Apple silicon, or CC for a cross build' >&2; exit 2; }
set -e; H=$(cd "$(dirname "$0")"; pwd); W=${CMP:-$H/work}; C=${CC:-cc}; mkdir -p $W/so $W/bin $W/build $W/out
$C -O2 -w $H/pqb.c -o $W/bin/pqb
make -s -C $H/../../code CC="$C" OUT=$W/build/ours
$C -O2 -dynamiclib -I$H/../../code/include $H/plugs/ours/plug.c $W/build/ours/libfastpq.a -Wl,-dead_strip -o $W/so/ours-0.so
[ -z "$CC" ] || exit 0
for a in kem512 kem768 kem1024 dsa44 dsa65 dsa87; do
  for i in $(seq ${RUNS:-8}); do echo RUN $i; STK=$((i * 272)) $W/bin/pqb 15 100 w $a ours=$W/so/ours-0.so; done > $W/out/$a-w.txt
done
