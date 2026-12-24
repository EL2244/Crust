#!/bin/bash
# run.sh [DIR] [setup] : builds the prototype, compiles the registry, makes 4,096 payments with their wallet proofs and a
# batch of each size, and then writes the .out files of steps/bench.py and steps/checks.sh. "setup" stops before these.
# LARGE=1 adds the largest closes, which need 12 GB of memory.
set -eo pipefail; W=$(realpath -m "${1:-$(dirname "$0")/work}"); cd "$(dirname "$0")"; mkdir -p $W; ulimit -s 65536; B=$(realpath ../../shared/wallet-proof/batch)
sh cell/proofs.sh build $W; bash $B/build.sh; bash steps/build.sh
python3 steps/registry.py $W > steps/registry.out 2> /dev/null
python3 steps/levels.py $W > steps/levels.out
if [ ! -f $W/all.rec ]; then
  sh cell/proofs.sh make $W 4096 0 0 $W/p00
  seq -w 0 15 | xargs -P ${JOBS:-8} -I{} sh -c "sh cell/proofs.sh make $W 4096 \$((256 * (1{} - 100))) 256 $W/p{}"
  for x in txs items rec; do cat $W/p??.$x > $W/all.$x; rm "$W"/p??."$x"; done
fi
for b in small large; do [ -f $W/$b.batch ] || (cd "$W"; $B/bin/prove $b.kf all.rec $b.batch 1 > /dev/null 2>&1); done
[ "$2" = setup ] && exit
python3 steps/bench.py $W $W/all.rec ${LARGE:+large} | tee steps/bench.out
bash steps/checks.sh $W
