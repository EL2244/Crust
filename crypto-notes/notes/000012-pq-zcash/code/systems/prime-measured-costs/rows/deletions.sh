#!/bin/sh
# usage: deletions.sh CHECK [JOBS]   Writes deletions.out, a line for each place in the source that adds constraints.
# "tests caught": the place alone refuses some false statement, edited witness or false value. "lean refused": the Lean check refuses the circuits without it.
# CHECK is the program that lean/systems/prime-lean-checks/tools/check-files.sh builds. About three core-hours.
cd "$(dirname "$0")"
export LC_ALL=C B=target/tamper/release/prime-rows T=${T:-$(mktemp -d)}
if [ "$1" = one ]; then
  p=$2; shift 2; D=$T/$p; [ -s $D.line ] && exit
  DELETE=$p $B files $D "$@" > /dev/null; ulimit -s 1000000
  r=$($CHECK $D relation 2> /dev/null) || exit 255
  case $r in *false*) b=refused;; *) b=passed;; esac
  rm -r "$D"; echo "$p ($*) $b" > $D.line
  exit
fi
cargo build -q --release --features tamper --target-dir target/tamper || exit 1
for e in "SHAPES=1 BIG=40 ALLGA=1 LONG=1 CELL=1" "BIG=6 SPEND=2 OUT=4 GRP=2 ONLY=1" FORGE=1; do
  (env NEG=1 QUICK=1 $e $B chain || echo failed) > "$T/$e.tests" &
done
$B places | CHECK=$1 xargs -L1 -P${2:-1} sh $0 one || exit 1
wait; grep -qx failed $T/*.tests && exit 1
cat $T/*.line | sort -t: -k1,1 -k2,2n -k3,3n | while read p rest; do
  if cat $T/*.tests | grep -qx "caught $p"; then a=caught; else a=passed; fi
  f=${p%%:*}; l=${p#*:}
  printf '%s\n' "$p ${rest% *}: tests $a, lean ${rest##* }: $(sed -n "${l%%:*}p" src/$f | sed 's/^ *//' | cut -c1-90)"
done > deletions.out
for x in "tests caught" "lean refused" "tests passed, lean passed" ""; do echo "${x:-places}: $(grep -c "$x" deletions.out)"; done > $T/sum; cat $T/sum >> deletions.out
