#!/bin/sh
# run.sh [RUNS]: on macOS with Apple silicon. The second program has the library's writes of DIT = 1 replaced by nop.
# BUILD_ONLY=1 with CC builds them on another machine.
set -e
[ "$(uname -sm)" = 'Darwin arm64' ] || [ -n "$BUILD_ONLY" ] || { echo 'run.sh needs macOS on Apple silicon' >&2; exit 2; }
cd "$(dirname "$0")"
make -s -C ../../code OUT=build/dmp
lib=../../code/build/dmp/libfastpq.a
mkdir -p target
perl -0777 -pe 's/\x5f\x41\x03\xd5/\x1f\x20\x03\xd5/g' < $lib > target/nodit.a
${CC:-cc} -O2 -mcpu=apple-m1 -I../../code/include probe.c library.c $lib -o target/probe
${CC:-cc} -O2 -mcpu=apple-m1 -I../../code/include probe.c library.c target/nodit.a -o target/probe-nodit
[ -z "$BUILD_ONLY" ] || exit 0
for i in $(seq ${1:-8}); do
  target/probe 15
  target/probe-nodit 15 | sed -n 's/ key/ key, DIT not set/p'
done | awk -F '\t' -v OFS='\t' '{ k = $1 OFS $2; for (i = 3; i < 7; i++) s[k, i] += $i; if (!(k in o)) o[k] = ++n }
  END { print "cpu", "call", "hits, class 1", "trials", "hits, class 0", "trials"
        for (j = 1; j <= n; j++) for (k in o) if (o[k] == j) print k, s[k, 3], s[k, 4], s[k, 5], s[k, 6] }'
