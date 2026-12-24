#!/bin/sh
# writes the saved outputs, after build.sh, and stops if a test fails; "run.sh times" writes
# merge_times.out instead
# PIN is the command that pins a timed run to one core
set -e
cd "$(dirname "$0")"
if [ "$1" = times ]; then
  PIN=${PIN:-taskset -c 0}
  {
    echo "machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')," \
      "one core; $(g++ --version | head -1)"
    for p in tuned tuned-late; do
      for v in hashed riding; do
        for run in 1 2 3; do
          echo "== $p-$v, depth 63, run $run"
          $PIN bin/$p-$v 63 many 2>&1 >/dev/null
        done
      done
    done
    for p in tuned-hashed tuned-riding tuned-late-hashed tuned-late-riding; do
      echo "== $p, 4096 nodes"
      $PIN bin/$p 4095 many 2>&1 >/dev/null
    done
  } > merge_times.out
  exit
fi
for s in block_sizes bounds completeness; do
  python3 $s.py > $s.out
done
bin/kernels-test > kernels_test.out
for v in hashed riding; do
  bin/tuned-$v 61 > tuned/$v.out
  bin/tuned-late-$v 61 > tuned/late-$v.out
done
controls() {
  for c in "$@"; do
    for v in hashed riding; do
      echo "== $c-$v"
      bin/control-$c-$v 5 rule > tuned/control.tmp
      sed -n '1p; /merges,/p; /^replay/,$p' tuned/control.tmp
    done
  done
  rm tuned/control.tmp
}
controls NO_CLAIM_62 NO_CLAIMS_61_63 NO_PUBLIC_RANGES SYMBOL_OUTSIDE_LINK SYMBOL_READS_PLANES \
  FREE_IDLE_ROWS NO_PLANE_CAP > tuned/controls.out
controls ONE_CLAIM ONE_CLAIM-late > tuned/claims.out
jobs=
for p in hashed riding late-hashed late-riding; do
  bin/tuned-$p 4095 many > tuned/many-$p.tmp &
  jobs="$jobs $!"
done
for j in $jobs; do wait $j; done
for p in hashed riding late-hashed late-riding; do
  sed -n '1p; /merges,/,$p' tuned/many-$p.tmp
  rm "tuned/many-$p.tmp"
done > tuned/many.out
