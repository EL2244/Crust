#!/bin/sh
# writes 4,096 leaves into leaves/, with eight processes
cd "$(dirname "$0")"
for k in 0 1 2 3 4 5 6 7; do bin/make_leaves $((512 * k)) $((512 * k + 512)) & done
wait
test "$(ls leaves | wc -l)" = 4096
