#!/bin/bash
# times.sh : times on one core, in work/. Run run.sh first. RUN may name a wrapper that pins the core.
cd "$(dirname "$0")/work" || exit; ulimit -s 65536; export OMP_NUM_THREADS=1
grep -m1 'model name' /proc/cpuinfo
size=$(od -An -tu4 -j12 -N4 union.prog)
for n in 128 256 512 1024; do head -c $((size * n)) full > part; $RUN ../bin/seal prove . 1 part list timed 3 2>&1; done
