#!/bin/bash
# sweep.sh CPUS FLAGS SUFFIX...: the prefetcher's page walks by class of scalar, after training at each group of four code offsets (count.c);
# prints a row for each group, of which rows.py trained keeps those of results/trained-granite-rapids.csv.  FLAGS: - or -b (SSBD).  Needs 'make count'.  sweep.sh summary FILE: the largest differences.
# STRIDE and TOPS=1 pass a stride and the classes by top byte to count (-s, -t), LINK picks the link.
# SUFFIX is gcc:selected and the like (narrow.sh), or control for the control stride; OPS may name ecdh_with, keys8 and sign8.  STRIDE=none leaves the training out; CALLS (256 a class).
b=$(cd "$(dirname "$0")" && pwd)/build
if [ $1 = summary ]; then exec python3 - $2 <<'E'
import collections, csv, sys
d = collections.defaultdict(list)
for r in csv.DictReader(open(sys.argv[1])):
    for c in ("runs8", "runs13", "sparse"):
        d[r["backend"], r["curve"], r["operation"], r["ssbd"]].append((float(r[c]), float(r[c]) / max(float(r[c + "_error"]), 0.02), c, r["offset"]))
for k, v in sorted(d.items()):
    v = sorted((x for x in v if abs(x[1]) > 5 and abs(x[0]) > 0.1), key=lambda x: -abs(x[0]))
    print(*k, f"{len({x[3] for x in v})} offsets differ", *(f"{e:+.2f} ({c}, offset {o}, {abs(z):.0f} errors)" for e, z, c, o in v[:1]))
E
fi
cpus=$1; flags=${2#-}; shift 2; queue=$(mktemp -d) || exit 1; train="-q 4 -s ${STRIDE:-8}"; [ "$STRIDE" != none ] || train=
for x in "$@"; do [ $x = control ] && echo $x - stride || for op in ${OPS:-ecdh_fixed ecdsa_sign mul_base}; do for curve in P-521 P-384; do echo $x $curve $op; done; done; done > $queue/jobs
for c in ${cpus//,/ }; do
    while set -- $(flock $queue/lock sed -i -e '1w /dev/stdout' -e 1d $queue/jobs); [ $# = 3 ]; do
        case $1 in control) a=$b/0/controls.so ;; *) a=$b/probe/${LINK:-0}/${1/:/.so:} ;; esac
        taskset -c $c $b/count $a $2 $3 ${CALLS:-256} 114 $train ${flags:+-$flags} ${TOPS:+-t} > $queue/out.$1.$2.$3 || touch $queue/failed
    done &
done
wait; echo backend,curve,operation,ssbd,offset,random,runs8,runs8_error,runs13,runs13_error,sparse,sparse_error; cat $queue/out.*; [ -e $queue/failed ] && status=1; rm -r "$queue"; exit ${status:-0}
