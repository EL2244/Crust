#!/bin/bash
# stores.sh: sizes of a store in the two chained programs. The output is stores.out.
H=$(dirname "$(realpath "$0")"); W=$(mktemp -d) || exit 1; trap 'rm -rf "$W"' EXIT
for d in chained-65 chained-44; do M=$H/../../../$d/moulin
  gcc -O1 -w -I$M/gen/c $M/caller/glue.c $H/stores.c -o $W/stores && echo "$d, MB" && $W/stores || exit 1; done
