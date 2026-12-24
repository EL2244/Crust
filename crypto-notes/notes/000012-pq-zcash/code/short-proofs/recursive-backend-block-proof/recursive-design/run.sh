#!/bin/bash
# run.sh DIR [shape..] : proves DIR/input.0, input.1, .. under each shape, checks each proof against DIR/list, and prints the lengths
. "$(dirname "$0")/common.sh"
for s in $(shapes "$@"); do image $s
 $T p $img $prog proof.$s $(pairs) > log.$s || exit 1
 echo "$s: accumulator $prog, $(sed -n 's/MEAN n \([0-9]*\) G BLAKE2b bytes \([0-9]*\) \[\([0-9]*\) \([0-9]*\).*accepted \([0-9]*\).*/mean \2 bytes (\3 to \4), accepted \5 of \1/p' log.$s)"
done
