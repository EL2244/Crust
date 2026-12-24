#!/bin/bash
# neighbours.sh CORE "OTHER CORES" SECONDS DENSE.so ADAPTERS...: one P-521 ECDH every 0.3, 1 and 3 ms on CORE, while the first 0, 2, 4, 8, 15 and all of
# the other cores run DENSE back to back.  For a machine of one's own.
set -eo pipefail
cd "$(dirname "$0")"; c=$1 others=($2) s=$3 dense=$4; shift 4
export OPS=ecdh
for n in 0 2 4 8 15 ${#others[@]}; do
    pids=
    for o in "${others[@]:0:n}"; do GAPS=1 ON=100000 ./counted start $o $((s + 3)) $dense > /dev/null & pids="$pids $!"; done
    sleep 1; GAPS=300,1000,3000 ON=0 SPAN=60000 ./counted start $c $s "$@" | grep P-521 | sed "s/^/$n,/"
    for q in $pids; do wait $q; done
done
