#!/bin/bash
# measure.sh binary dir program shape [proofs [checks]] : proves the block in dir under a shape, and checks the first proof.
# dir holds the program (with .ops and .map), one or more files input*, list, secret and src. With LG=1 the time of each phase is printed.
B=$(realpath "$1"); S=$(realpath "$4"); cd "$2" || exit; ulimit -s 65536; export SECRET=secret OMP_STACKSIZE=64M
W=$(mktemp -d) || exit; trap 'rm -r "$W"' EXIT
pin=$($B m $W/img 1 1 1 $3 $S src) || { echo "$pin"; exit 1; }
$B p $W/img $3 $W/proof $(for i in $(seq ${5:-1}); do ls input* | sed -n "$(( (i - 1) % $(ls input* | wc -l) + 1 ))p"; echo list; done)
ROUNDS=$W/rounds env -u LG $B v $W/img ${pin:0:64} list $W/proof.0 ${6:-10} | tail -1
[ -z "$ROUNDS_OUT" ] || cp $W/rounds "$ROUNDS_OUT"
