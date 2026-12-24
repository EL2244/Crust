#!/bin/bash
# times_avx2.sh DIR : times some lines of runs.txt on both builds. JOBS, RUNS and RUN are as in run.sh.
here=$(dirname "$0"); p='^base 256 base-(16|128|1024 9)|^w 256 (w-16|w-128 |w-1024|R-72411-(16|80|912))'
echo "== AVX-512 and GFNI"; bash $here/run.sh $1/wide sizes "$p" 2>&1 > /dev/null
echo "== AVX2 and PCLMULQDQ"; for s in base w; do AVX2=1 sh $here/build.sh $s $1/avx2/$s 2> /dev/null; ln -sfn ../../wide/$s/256 $1/avx2/$s/256; done; bash $here/run.sh $1/avx2 sizes "$p" 2>&1 > /dev/null
