#!/bin/bash
# times.sh : proving times of the two prototypes on one core, in milliseconds
cd "$(dirname "$0")"; grep -m1 'model name' /proc/cpuinfo
for n in "128 120" "512 455" "1024 910"; do r=$(bash pile-proof/run.sh $n 21 0 -1 2>&1) || exit 1; echo "pile proof, $n:" $(echo "$r" | grep '^prove least'); done
cd half-step-proof || exit; T=$(mktemp -d) || exit; ulimit -s 262144
for K in 64 128 256 512; do e=$((K>511?1022:2*K)); bash ../../../shared/group-proof/build.sh $T/h -DKS=$K -DFL_=20 || exit 1; [ -x $T/h ] || exit 1
  python3 generate.py $K $T/d 1 2 $e 1 1 3 $((e-K)) $((e-1)); echo "half steps, K $K, median of 21:" $($T/h $T/d.stm $T/d.wit 21 2>&1 | grep '^prove'); done; rm -r "$T"
