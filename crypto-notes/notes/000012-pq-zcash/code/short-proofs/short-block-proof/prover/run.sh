#!/bin/sh
# run.sh [DIRECTORY]: sizes and tests on standard output (run.out), times on standard error. Needs 6 GB of memory.
# run.sh DIRECTORY times: the timed runs of times.out, on one core, after the first form
set -e; w=$(realpath -m "${1:-/tmp/short-block}"); cd "$(dirname "$0")"; mkdir -p $w; . ./sets.sh; p=$(nproc)
if [ "$2" = times ]; then
  grep -m1 'model name' /proc/cpuinfo
  for s in 100 112 124; do $w/wallets $s 64 2 $w/t 1; for c in 1 0; do echo "set $s, 1024 cells, cuts $c"; LAYOUT=$(layout $s 10 $c 1) $w/block.$s.10 $w/cells.$s 10 $c 1024 5 >/dev/null; done; done 2>&1
  echo "set 112, 64 cells, cuts 1"; LAYOUT=$(layout 112 6 1 1) $w/block.112.6 $w/cells.112 6 1 64 5 2>&1 >/dev/null
  LAYOUT=$(layout 112 6 1 1) $w/bodies $w/cells.112 6 1 2>&1 >/dev/null; exit
fi
sh build.sh wallets $w/wallets; $w/wallets 112 test
for s in 100 112 124; do $w/wallets $s 1024 1 $w/cells.$s $p
  for l in 10 6; do sh build.sh block $w/block.$s.$l $(flags $s $l)
    for c in 1 0; do for k in 1 0; do KEEL=$k LAYOUT=$(layout $s $l $c $k) $w/block.$s.$l $w/cells.$s $l $c; done; done; done; done
for t in keel reader cuts bodies; do sh build.sh test_$t $w/$t $(flags 112 6); done; export LAYOUT=$(layout 112 6 1 1)
echo "== the keel on a random table"; $w/keel 6 10
echo "== the reader on a random table"; $w/reader 6; $w/reader 6 200
echo "== the reader on cells"; $w/bodies $w/cells.112 6 1
echo "== forgeries"; $w/wallets 112 false $w/false; sh build.sh test_forgeries $w/forgeries $(flags 112 6); $w/forgeries $w/false 1; $w/forgeries $w/false 0
echo "== faults"; $w/cuts $w/cells.112 6 1 10; $w/cuts $w/cells.112 6 0 10; $w/cuts $w/cells.112 6 1 300 7
sh build.sh test_cuts $w/cuts124 $(flags 124 6); LAYOUT=$(layout 124 6 1 1) $w/cuts124 $w/cells.124 6 1 3
echo "== the reader on 1,024 cells"; sh build.sh test_bodies $w/bodies10 $(flags 112 10); LAYOUT=$(layout 112 10 1 1) $w/bodies10 $w/cells.112 10 1
