#!/bin/sh
# the extractor on all cases, then the six false statements at full size; writes extractor.out and planted.out
set -e
cd "$(dirname "$0")"
./planted 0 8 320 > extractor.out
for c in 5 6 7 8 9 10; do ./planted 1 256 $c; done > planted.out
