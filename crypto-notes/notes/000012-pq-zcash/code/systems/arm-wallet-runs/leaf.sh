#!/bin/bash
# leaf.sh [x86 | measure]: the main shape of the BLAKE3 leaf proof. Writes leaf.out.
. "$(dirname "$0")/runs.sh"; rust leaf leaf || exit 1; [ -x "$W/leaf" ] || { echo "leaf was not built" >&2; exit 1; }
all() { run main $W/leaf 11,49,1,1,8,0,512,6,12,48,18,4,12,28,19; }
finish
