#!/bin/bash
# times.sh : times on one core, in work/. Run run.sh first. RUN and RUN8 may name wrappers that pin one core and eight.
cd "$(dirname "$0")/work" || { echo "run run.sh first" >&2; exit 1; }; B=../bin; [ -x $B/prove ] || { echo "run run.sh first" >&2; exit 1; }; ulimit -s 65536; export OMP_NUM_THREADS=1
grep -m1 'model name' /proc/cpuinfo
echo "== prover, 1,024 distinct pairs, five runs"; $RUN $B/prove batch.kf full timed 5 2>&1
size=$(od -An -tu4 -j12 -N4 union.prog)
for n in 1 75 128 512; do echo "== prover, $n pairs"; head -c $((size * n)) full > part; $RUN $B/prove batch.kf part few 5 2>&1; done
echo "== prover on eight cores, 1,024 and 128 pairs"; head -c $((size * 128)) full > part
for f in full part; do OMP_NUM_THREADS=8 $RUN8 $B/prove batch.kf $f few 5 2>&1; done
echo "== admission"; $RUN $B/prove batch.kf full 2>&1
echo "== compiled verifier"; $RUN $B/check batch.kf verifier timed 0 50 2>&1
echo "== extractor, errors up to the bound"; $RUN $B/extract batch.kf full corrupt 7175 1025,270,77,19 1433259,158165,19919,2515 2>&1 | grep -v ^level
