#!/bin/bash
# prepare.sh DIR : from the circuit files c.ID, the block file k, key and tag in DIR, writes the master table and the two
# programs (DIR/sent: the accumulator is sent; DIR/suffix: the suffix rounds move it), and checks them against the files
B=$(cd "$(dirname "$0")/../bin" && pwd); cd "$1" || exit 1; set -eo pipefail
$B/master-table write . tables
$B/master-table check . tables k
python3 $B/../recursive-design/check_key.py .
for x in sent:0 suffix:18; do n=${x%:*}
 $B/compile-seal . $n.program tag $(od -An -tx1 -v key | tr -d ' \n') 65 3 0 ${x#*:} 54 1 555454444455 | cut -d'|' -f1
 $B/check-seal-import . $n.program 64
 cat $n.program tables > $n; cp $n.program.ops $n.ops; cp $n.program.map $n.map
done
