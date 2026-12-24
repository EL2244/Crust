#!/bin/bash
# build.sh : bin/epoch, and bin/box-check, which tests the rows with the box's own code (clang)
cd "$(dirname "$0")" || exit 1; S=../../../shared; C=../common; O=bin/o; . $C/objects.sh
$P -DHOOKS epoch.cc $O/*.o -o bin/epoch & p=$!
clang -O2 -march=native -w box_check.c -lm -lpthread -o bin/box-check || exit 1; wait $p || exit 1
