#!/bin/sh
# all modes of the simulator; writes simulate.out
set -e
cd "$(dirname "$0")"
{ ./simulate 0 16 1; for s in 1 2 3 4 5; do ./simulate 1 256 $s; ./simulate 2 256 $s; done; ./simulate 3 8 1; } > simulate.out
