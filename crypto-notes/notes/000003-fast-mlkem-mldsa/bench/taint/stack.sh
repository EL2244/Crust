#!/bin/sh
# stack.sh: stack depths in bytes for gcc and clang with the options of check-options, as lines of ../results/stack.tsv.
set -e
cd "$(dirname "$0")/../../code"
for c in gcc clang; do for o in -O1 -O2 -O3 -Os '-O2 -fno-omit-frame-pointer -fstack-protector-strong'; do
  rm -rf build/stack; make -s -j8 OUT=build/stack CC=$c CFLAGS="$o" build/stack/stack
  build/stack/stack > build/stack/depths; sed "s/^/$(uname -m)	$c $($c -dumpversion | cut -d. -f1)	$o	/" build/stack/depths
done; done
