#!/bin/bash
# times.sh : sizes, hash calls of Check and times of the two prototypes on one core, 40 proofs each. PIN is a command prefix, such as taskset -c 2
cd "$(dirname "$0")"; T=$(mktemp -d) || exit; ulimit -s 262144
for a in "512 0" "1024 0" "512 1" "1024 1"; do set -- $a; BUILD=$T/lift-$2-$1 bash lift-proof/run.sh $1 $(($1*8/9)) 0 $2 > /dev/null & done; wait
for n in 128 256 512 1024; do BUILD=$T/head-$n bash head-proof/run.sh $n $((n*8/9)) 0 > /dev/null & done; wait
for d in lift-0-512 lift-0-1024 lift-1-512 lift-1-1024 head-128 head-256 head-512 head-1024; do [ -x $T/$d/${d%%-*} ] || { echo "build failed: $d" >&2; exit 1; }; done
grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs
$PIN bash -c "for d in lift-0-512 lift-0-1024 lift-1-512 lift-1-1024 head-128 head-256 head-512 head-1024; do $T/\$d/\${d%%-*} $T/\$d/data 41 t 2>&1 | grep -v ^refused | sort; done"
rm -r "$T"
