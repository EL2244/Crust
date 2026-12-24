#!/bin/sh
# The extractor for H on a full table, 16,380 lines, with every level spoiled down to its agreement. About 2.5 minutes.
# Build first with ../../sets/pruned-epoch-nonspend/build.sh.
cd "$(dirname "$0")" || exit 1
ulimit -s 65536; export OMP_STACKSIZE=64M
../../sets/pruned-epoch-nonspend/bin/extract-16384 4 12 "0,56,16,19;4,36,16,16;4,25,16,17:8,8" 4 x 0 4095 4095 4095 4095
