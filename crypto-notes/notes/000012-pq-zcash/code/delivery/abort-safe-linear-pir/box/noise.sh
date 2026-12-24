#!/bin/bash
# noise and failure bound a digit, on random tables and on tables with every entry +-30720
set -e; cd "$(dirname "$0")/bin"; ulimit -s 65536
for kind in 0 1; do for s in "24576 64 1 1" "24576 64 1 0" "44800 64 1 1" "44800 64 1 0" "59328 64 4 4" "143360 64 2 2" "176128 64 1 0"; do ./noise $s $kind 10; done; done
